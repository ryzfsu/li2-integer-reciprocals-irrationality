/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G003.Coordinates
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
def q11EdgeS000G003082P06U : Rat := ((7031958556020700270521 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082P06LogArgument : Rat := ((49449385910030941516026249556551642581611441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082P06AtanArgument : Rat := ((7031958556020700270521 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082P06U_exact : q11EdgeS000G003082X - pinnedEdge 6 = q11EdgeS000G003082P06U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (32 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (7031958556020700270521 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 6) = N3.frac (7031958556020700270521) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P06U = N3.frac (7031958556020700270521) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031958556020700270521 : Int) * 5000036031976438645000 = (7031958556020700270521 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 6) = q11EdgeS000G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P06LogArgument_exact : q11EdgeS000G003082P06U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P06LogArgument := by
  have hBridge1 : q11EdgeS000G003082P06U = N3.frac (7031958556020700270521) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031958556020700270521 : Int) * (7031958556020700270521 : Int) * (25000360321062689776075068417449436025000000 : Int) = (49448441133592732024803749556551642581611441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082P06U * q11EdgeS000G003082P06U) = N3.frac (49448441133592732024803749556551642581611441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06U ^ 2) = (q11EdgeS000G003082P06U * q11EdgeS000G003082P06U) := pow_two q11EdgeS000G003082P06U
  have hBridge8 : (q11EdgeS000G003082P06U ^ 2) = N3.frac (49448441133592732024803749556551642581611441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt10 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6147443170000000 : Int) * (6147443170000000 : Int) * (1000014412842507591043002736697977441 : Int) = (37791057528379648900000000000000 : Int) * 1000007206395287729 * 1000007206395287729 := rfl
  have hBridge14 : (q11EdgeS000G003082Y * q11EdgeS000G003082Y) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G003082Y ^ 2) = (q11EdgeS000G003082Y * q11EdgeS000G003082Y) := pow_two q11EdgeS000G003082Y
  have hBridge16 : (q11EdgeS000G003082Y ^ 2) = N3.frac (37791057528379648900000000000000) (1000014412842507591043002736697977441) := hBridge15.trans hBridge14
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000014412842507591043002736697977441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49448441133592732024803749556551642581611441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P06U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P06LogArgument = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 = (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P06U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P06AtanArgument_exact : q11EdgeS000G003082P06U / q11EdgeS000G003082Y = q11EdgeS000G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P06U = N3.frac (7031958556020700270521) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031958556020700270521 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (7031958556020700270521 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P06U / q11EdgeS000G003082Y) = N3.frac (7031958556020700270521) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P06AtanArgument = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031958556020700270521 : Int) * 30737215850000000000 = (7031958556020700270521 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P06U / q11EdgeS000G003082Y) = q11EdgeS000G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P06LogK : Int := 1
def q11EdgeS000G003082P06LogDown : Rat := ((1087387823539 : Rat) / 1099511627776)
def q11EdgeS000G003082P06LogUp : Rat := ((271846955885 : Rat) / 274877906944)
def q11EdgeS000G003082P06LogY : Rat := ((-12123804237 : Rat) / 2186899451315)
theorem q11EdgeS000G003082P06LogK_exact : logRed q11EdgeS000G003082P06LogArgument = q11EdgeS000G003082P06LogK := by
  have hBridge1 : q11EdgeS000G003082P06LogArgument = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11483345996284773887262857153653392346161839 : Int) * 49449385910030941516026249556551642581611441 + (22713448942985361435439393612310018169702240 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P06LogArgument.num = (49449385910030941516026249556551642581611441 : Int) ∧ q11EdgeS000G003082P06LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-11483345996284773887262857153653392346161839) (22713448942985361435439393612310018169702240) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49449385910030941516026249556551642581611441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49449385910030941516026249556551642581611441 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49449385910030941516026249556551642581611441 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49449385910030941516026249556551642581611441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P06LogArgument / pow2z (1 : Int)) = N3.frac (49449385910030941516026249556551642581611441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50000720642125379552150136834898872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000720642125379552150136834898872049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49449385910030941516026249556551642581611441 : Int) * 3 ≤ (4 : Int) * 50000720642125379552150136834898872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51654724838408693660521798669940560455165677 rfl
  have hBridge42 : (q11EdgeS000G003082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50000720642125379552150136834898872050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50000720642125379552150136834898872049999999 rfl
  have hInt45 : (2 : Int) * 50000720642125379552150136834898872050000000 ≤ (49449385910030941516026249556551642581611441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48346716445842065443778474999857183644834323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49449385910030941516026249556551642581611441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G003082P06LogDown_exact : rdn (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK) = q11EdgeS000G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogArgument = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49449385910030941516026249556551642581611441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK) = N3.frac (49449385910030941516026249556551642581611441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000720642125379552150136834898872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087387823539 : Int) * 50000720642125379552150136834898872050000000 ≤ (49449385910030941516026249556551642581611441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39452602445047000406776042698611234104985216 rfl
  have hInt18 : (49449385910030941516026249556551642581611441 : Int) * 1099511627776 < ((1087387823539 : Int)+1) * 50000720642125379552150136834898872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10548118197078379145374094136287637945014783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK)) = N3.frac (1087387823539) 1099511627776 := root129_rdn_cert (1087387823539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P06LogDown = N3.frac (1087387823539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087387823539 : Int) * 1099511627776 = (1087387823539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK)) = q11EdgeS000G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P06LogUp_exact : rup (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK) = q11EdgeS000G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogArgument = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49449385910030941516026249556551642581611441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (49449385910030941516026249556551642581611441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK) = N3.frac (49449385910030941516026249556551642581611441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000720642125379552150136834898872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087387823540 : Int)-1) * 50000720642125379552150136834898872050000000 < (49449385910030941516026249556551642581611441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39452602445047000406776042698611234104985215 rfl
  have hInt18 : (49449385910030941516026249556551642581611441 : Int) * 1099511627776 ≤ (1087387823540 : Int) * 50000720642125379552150136834898872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10548118197078379145374094136287637945014784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK)) = N3.frac (1087387823540) 1099511627776 := root129_rup_cert (1087387823540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P06LogUp = N3.frac (271846955885) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087387823540 : Int) * 274877906944 = (271846955885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P06LogArgument / pow2z q11EdgeS000G003082P06LogK)) = q11EdgeS000G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P06LogY_exact : logCoordinate q11EdgeS000G003082P06LogDown = q11EdgeS000G003082P06LogY := by
  have hBridge1 : q11EdgeS000G003082P06LogDown = N3.frac (1087387823539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087387823539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12123804237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P06LogDown - (1 : Rat)) = N3.frac (-12123804237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087387823539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186899451315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P06LogDown + (1 : Rat)) = N3.frac (2186899451315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12123804237 : Int) * 1099511627776 * (2186899451315 : Int) = (-12123804237 : Int) * 1099511627776 * (2186899451315 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P06LogDown - (1 : Rat)) / (q11EdgeS000G003082P06LogDown + (1 : Rat))) = N3.frac (-12123804237) (2186899451315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P06LogDown = ((q11EdgeS000G003082P06LogDown - (1 : Rat)) / (q11EdgeS000G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P06LogDown = N3.frac (-12123804237) (2186899451315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt23 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12123804237 : Int) * 2186899451315 = (-12123804237 : Int) * 2186899451315 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P06LogDown = q11EdgeS000G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P06LogH0 : Rat := ((192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868 : Rat) / 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125)
def q11EdgeS000G003082P06LogH1 : Rat := ((40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741 : Rat) / 120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375)
def q11EdgeS000G003082P06LogH2 : Rat := ((1684624640539155030700221219870705179927609362155150610482986656289915589088 : Rat) / 8422938290241012669799514246883706029428979673998837538417077198893488953125)
def q11EdgeS000G003082P06LogH3 : Rat := ((251604456538273317251872486846897232843840859417127 : Rat) / 1761189094745950885666198117516560634471781645748125)
def q11EdgeS000G003082P06LogH4 : Rat := ((52609144191442922499890996 : Rat) / 473470391806022957467693275)
def q11EdgeS000G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P06LogP1 : Rat := ((146986629177099152169 : Rat) / 4782529210161848055229225)
def q11EdgeS000G003082P06LogP2 : Rat := ((21605069156846055783522806300978617404561 : Rat) / 22872585646051310203457118409305982265867294100625)
def q11EdgeS000G003082P06LogP3 : Rat := ((3175656288502913441796019204114374369356074792214580373642809 : Rat) / 109388808964168995711682003206281896486090645116868019979442561024590765625)
def q11EdgeS000G003082P06LogP4 : Rat := ((466779013272100739762403801260503548683548191698321513942271971093109707943602721 : Rat) / 523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625)
def q11EdgeS000G003082P06LogP5 : Rat := ((68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849 : Rat) / 2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625)
def q11EdgeS000G003082P06LogP6 : Rat := ((10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481 : Rat) / 11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625)
theorem q11EdgeS000G003082P06LogH6_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 6 0 = q11EdgeS000G003082P06LogH6 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P06LogH5_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 5 1 = q11EdgeS000G003082P06LogH5 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782529210161848055229225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH6)) = q11EdgeS000G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 5 0 q11EdgeS000G003082P06LogH6 q11EdgeS000G003082P06LogH5 q11EdgeS000G003082P06LogH6_exact hBridge32
theorem q11EdgeS000G003082P06LogH4_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 4 2 = q11EdgeS000G003082P06LogH4 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH4 = N3.frac (52609144191442922499890996) (473470391806022957467693275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52607821311780328607521475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (1 : Int) * (52607821311780328607521475 : Int) = (146986629177099152169 : Int) * 4782529210161848055229225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH5) = N3.frac (146986629177099152169) (52607821311780328607521475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52607821311780328607521475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473470391806022957467693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52607821311780328607521475 + (146986629177099152169 : Int) * 9) * (473470391806022957467693275 : Int) = (52609144191442922499890996 : Int) * 9 * 52607821311780328607521475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH5)) = N3.frac (52609144191442922499890996) (473470391806022957467693275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473470391806022957467693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473470391806022957467693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52609144191442922499890996 : Int) * 473470391806022957467693275 = (52609144191442922499890996 : Int) * 473470391806022957467693275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH5)) = q11EdgeS000G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 4 1 q11EdgeS000G003082P06LogH5 q11EdgeS000G003082P06LogH4 q11EdgeS000G003082P06LogH5_exact hBridge32
theorem q11EdgeS000G003082P06LogH3_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 3 3 = q11EdgeS000G003082P06LogH3 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH3 = N3.frac (251604456538273317251872486846897232843840859417127) (1761189094745950885666198117516560634471781645748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH4 = N3.frac (52609144191442922499890996) (473470391806022957467693275) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473470391806022957467693275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251598442106564412238028302502365804924540235106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (52609144191442922499890996 : Int) * (251598442106564412238028302502365804924540235106875 : Int) = (859204529843573406312049218775417042946330036 : Int) * 4782529210161848055229225 * 473470391806022957467693275 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH4) = N3.frac (859204529843573406312049218775417042946330036) (251598442106564412238028302502365804924540235106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251598442106564412238028302502365804924540235106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1761189094745950885666198117516560634471781645748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251598442106564412238028302502365804924540235106875 + (859204529843573406312049218775417042946330036 : Int) * 7) * (1761189094745950885666198117516560634471781645748125 : Int) = (251604456538273317251872486846897232843840859417127 : Int) * 7 * 251598442106564412238028302502365804924540235106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH4)) = N3.frac (251604456538273317251872486846897232843840859417127) (1761189094745950885666198117516560634471781645748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1761189094745950885666198117516560634471781645748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1761189094745950885666198117516560634471781645748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251604456538273317251872486846897232843840859417127 : Int) * 1761189094745950885666198117516560634471781645748125 = (251604456538273317251872486846897232843840859417127 : Int) * 1761189094745950885666198117516560634471781645748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH4)) = q11EdgeS000G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 3 2 q11EdgeS000G003082P06LogH4 q11EdgeS000G003082P06LogH3 q11EdgeS000G003082P06LogH4_exact hBridge32
theorem q11EdgeS000G003082P06LogH2_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 2 4 = q11EdgeS000G003082P06LogH2 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH2 = N3.frac (1684624640539155030700221219870705179927609362155150610482986656289915589088) (8422938290241012669799514246883706029428979673998837538417077198893488953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH3 = N3.frac (251604456538273317251872486846897232843840859417127) (1761189094745950885666198117516560634471781645748125) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1761189094745950885666198117516560634471781645748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (251604456538273317251872486846897232843840859417127 : Int) * (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) = (36982490952496740318370493963974041813427355383102799571216511217798463 : Int) * 4782529210161848055229225 * 1761189094745950885666198117516560634471781645748125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH3) = N3.frac (36982490952496740318370493963974041813427355383102799571216511217798463) (8422938290241012669799514246883706029428979673998837538417077198893488953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8422938290241012669799514246883706029428979673998837538417077198893488953125 + (36982490952496740318370493963974041813427355383102799571216511217798463 : Int) * 5) * (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) = (1684624640539155030700221219870705179927609362155150610482986656289915589088 : Int) * 5 * 8422938290241012669799514246883706029428979673998837538417077198893488953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH3)) = N3.frac (1684624640539155030700221219870705179927609362155150610482986656289915589088) (8422938290241012669799514246883706029428979673998837538417077198893488953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1684624640539155030700221219870705179927609362155150610482986656289915589088 : Int) * 8422938290241012669799514246883706029428979673998837538417077198893488953125 = (1684624640539155030700221219870705179927609362155150610482986656289915589088 : Int) * 8422938290241012669799514246883706029428979673998837538417077198893488953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH3)) = q11EdgeS000G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 2 3 q11EdgeS000G003082P06LogH3 q11EdgeS000G003082P06LogH2 q11EdgeS000G003082P06LogH3_exact hBridge32
theorem q11EdgeS000G003082P06LogH1_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 1 5 = q11EdgeS000G003082P06LogH1 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH1 = N3.frac (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741) (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH2 = N3.frac (1684624640539155030700221219870705179927609362155150610482986656289915589088) (8422938290241012669799514246883706029428979673998837538417077198893488953125) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8422938290241012669799514246883706029428979673998837538417077198893488953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (1684624640539155030700221219870705179927609362155150610482986656289915589088 : Int) * (40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125 : Int) = (247617297341532736033507769647723114690242587337361978054890318213076039562478566244060987931872 : Int) * 4782529210161848055229225 * 8422938290241012669799514246883706029428979673998837538417077198893488953125 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH2) = N3.frac (247617297341532736033507769647723114690242587337361978054890318213076039562478566244060987931872) (40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125 + (247617297341532736033507769647723114690242587337361978054890318213076039562478566244060987931872 : Int) * 3) * (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 : Int) = (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741 : Int) * 3 * 40282948408468337214887543140950380308834926196692488668991272660159265855302047141393627427155078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH2)) = N3.frac (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741) (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741 : Int) * 120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 = (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741 : Int) * 120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH2)) = q11EdgeS000G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 1 4 q11EdgeS000G003082P06LogH2 q11EdgeS000G003082P06LogH1 q11EdgeS000G003082P06LogH2_exact hBridge32
theorem q11EdgeS000G003082P06LogH0_exact : hsum (q11EdgeS000G003082P06LogY ^ 2) 0 6 = q11EdgeS000G003082P06LogH0 := by
  have hBridge1 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt2 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge6 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge8 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P06LogH0 = N3.frac (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868) (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P06LogH1 = N3.frac (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741) (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375) := rfl
  have hInt19 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (146986629177099152169 : Int) * (40283691260360361813095643664259323478178996924454500754925437331113905083420734577092359610118873741 : Int) * (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) = (1973721329723779492191610610436002624708582830621983752396065268721551708463264092943699290888455732208640340612085764743 : Int) * 4782529210161848055229225 * 120848845225405011644662629422851140926504778590077466006973817980477797565906141424180882281465234375 := rfl
  have hBridge23 : ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH1) = N3.frac (1973721329723779492191610610436002624708582830621983752396065268721551708463264092943699290888455732208640340612085764743) (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 + (1973721329723779492191610610436002624708582830621983752396065268721551708463264092943699290888455732208640340612085764743 : Int) * 1) * (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) = (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868 : Int) * 1 * 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH1)) = N3.frac (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868) (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868 : Int) * 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 = (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868 : Int) * 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P06LogY ^ 2) * q11EdgeS000G003082P06LogH1)) = q11EdgeS000G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 0 5 q11EdgeS000G003082P06LogH1 q11EdgeS000G003082P06LogH0 q11EdgeS000G003082P06LogH1_exact hBridge32
theorem q11EdgeS000G003082P06LogP0_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P06LogP0 := by
  have hBridge1 : q11EdgeS000G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P06LogP1_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P06LogP1 := by
  have hBridge1 : q11EdgeS000G003082P06LogP1 = N3.frac (146986629177099152169) (4782529210161848055229225) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (146986629177099152169 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 1 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP0 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146986629177099152169 : Int) * 4782529210161848055229225 = (146986629177099152169 : Int) * 4782529210161848055229225 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP0 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 0 q11EdgeS000G003082P06LogP0 q11EdgeS000G003082P06LogP1 q11EdgeS000G003082P06LogP0_exact hBridge19
theorem q11EdgeS000G003082P06LogP2_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P06LogP2 := by
  have hBridge1 : q11EdgeS000G003082P06LogP2 = N3.frac (21605069156846055783522806300978617404561) (22872585646051310203457118409305982265867294100625) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP1 = N3.frac (146986629177099152169) (4782529210161848055229225) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22872585646051310203457118409305982265867294100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146986629177099152169 : Int) * (146986629177099152169 : Int) * (22872585646051310203457118409305982265867294100625 : Int) = (21605069156846055783522806300978617404561 : Int) * 4782529210161848055229225 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP1 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (21605069156846055783522806300978617404561) (22872585646051310203457118409305982265867294100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22872585646051310203457118409305982265867294100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22872585646051310203457118409305982265867294100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21605069156846055783522806300978617404561 : Int) * 22872585646051310203457118409305982265867294100625 = (21605069156846055783522806300978617404561 : Int) * 22872585646051310203457118409305982265867294100625 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP1 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 1 q11EdgeS000G003082P06LogP1 q11EdgeS000G003082P06LogP2 q11EdgeS000G003082P06LogP1_exact hBridge19
theorem q11EdgeS000G003082P06LogP3_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P06LogP3 := by
  have hBridge1 : q11EdgeS000G003082P06LogP3 = N3.frac (3175656288502913441796019204114374369356074792214580373642809) (109388808964168995711682003206281896486090645116868019979442561024590765625) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP2 = N3.frac (21605069156846055783522806300978617404561) (22872585646051310203457118409305982265867294100625) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (22872585646051310203457118409305982265867294100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109388808964168995711682003206281896486090645116868019979442561024590765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21605069156846055783522806300978617404561 : Int) * (146986629177099152169 : Int) * (109388808964168995711682003206281896486090645116868019979442561024590765625 : Int) = (3175656288502913441796019204114374369356074792214580373642809 : Int) * 22872585646051310203457118409305982265867294100625 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP2 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (3175656288502913441796019204114374369356074792214580373642809) (109388808964168995711682003206281896486090645116868019979442561024590765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109388808964168995711682003206281896486090645116868019979442561024590765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109388808964168995711682003206281896486090645116868019979442561024590765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3175656288502913441796019204114374369356074792214580373642809 : Int) * 109388808964168995711682003206281896486090645116868019979442561024590765625 = (3175656288502913441796019204114374369356074792214580373642809 : Int) * 109388808964168995711682003206281896486090645116868019979442561024590765625 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP2 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 2 q11EdgeS000G003082P06LogP2 q11EdgeS000G003082P06LogP3 q11EdgeS000G003082P06LogP2_exact hBridge19
theorem q11EdgeS000G003082P06LogP4_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P06LogP4 := by
  have hBridge1 : q11EdgeS000G003082P06LogP4 = N3.frac (466779013272100739762403801260503548683548191698321513942271971093109707943602721) (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP3 = N3.frac (3175656288502913441796019204114374369356074792214580373642809) (109388808964168995711682003206281896486090645116868019979442561024590765625) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (109388808964168995711682003206281896486090645116868019979442561024590765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3175656288502913441796019204114374369356074792214580373642809 : Int) * (146986629177099152169 : Int) * (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 : Int) = (466779013272100739762403801260503548683548191698321513942271971093109707943602721 : Int) * 109388808964168995711682003206281896486090645116868019979442561024590765625 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP3 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (466779013272100739762403801260503548683548191698321513942271971093109707943602721) (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466779013272100739762403801260503548683548191698321513942271971093109707943602721 : Int) * 523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 = (466779013272100739762403801260503548683548191698321513942271971093109707943602721 : Int) * 523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP3 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 3 q11EdgeS000G003082P06LogP3 q11EdgeS000G003082P06LogP4 q11EdgeS000G003082P06LogP3_exact hBridge19
theorem q11EdgeS000G003082P06LogP5_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P06LogP5 := by
  have hBridge1 : q11EdgeS000G003082P06LogP5 = N3.frac (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849) (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP4 = N3.frac (466779013272100739762403801260503548683548191698321513942271971093109707943602721) (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466779013272100739762403801260503548683548191698321513942271971093109707943602721 : Int) * (146986629177099152169 : Int) * (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 : Int) = (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849 : Int) * 523155174135952431362175884947407536478375664892110242454432112469600855263662949888228927625390625 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP4 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849) (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849 : Int) * 2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 = (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849 : Int) * 2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP4 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 4 q11EdgeS000G003082P06LogP4 q11EdgeS000G003082P06LogP5 q11EdgeS000G003082P06LogP4_exact hBridge19
theorem q11EdgeS000G003082P06LogP6_exact : (q11EdgeS000G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P06LogP6 := by
  have hBridge1 : q11EdgeS000G003082P06LogP6 = N3.frac (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481) (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625) := rfl
  have hBridge2 : q11EdgeS000G003082P06LogP5 = N3.frac (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849) (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625) := rfl
  have hBridge3 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hInt4 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge8 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge10 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge9.trans hBridge8
  have hInt11 : (2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68610273731478514986853435197546787168190088434654265120976881971710519988006891509532755356461451849 : Int) * (146986629177099152169 : Int) * (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 : Int) = (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481 : Int) * 2502004901752500661677136710298378720607608604998124876549879161219593561198813655466825698198192060741690767206414541015625 * 4782529210161848055229225 := rfl
  have hBridge15 : (q11EdgeS000G003082P06LogP5 * (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481) (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481 : Int) * 11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 = (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481 : Int) * 11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 := rfl
  have hBridge19 : (q11EdgeS000G003082P06LogP5 * (q11EdgeS000G003082P06LogY ^ 2)) = q11EdgeS000G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06LogY ^ 2) 5 q11EdgeS000G003082P06LogP5 q11EdgeS000G003082P06LogP6 q11EdgeS000G003082P06LogP5_exact hBridge19
def q11EdgeS000G003082P06LogPositive : QI := ⟨((749932243313 : Rat) / 1099511627776), ((749932243315 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P06LogPositive_exact : logPos q11EdgeS000G003082P06LogArgument q11EdgeS000G003082P06LogK = q11EdgeS000G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P06LogArgument q11EdgeS000G003082P06LogK q11EdgeS000G003082P06LogDown q11EdgeS000G003082P06LogUp q11EdgeS000G003082P06LogY q11EdgeS000G003082P06LogH0 q11EdgeS000G003082P06LogP6 q11EdgeS000G003082P06LogPositive
    q11EdgeS000G003082P06LogDown_exact q11EdgeS000G003082P06LogUp_exact q11EdgeS000G003082P06LogY_exact q11EdgeS000G003082P06LogH0_exact q11EdgeS000G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06LogDown = N3.frac (1087387823539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P06LogUp = N3.frac (271846955885) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G003082P06LogY = N3.frac (-12123804237) (2186899451315) := rfl
  have hBridge7 : q11EdgeS000G003082P06LogH0 = N3.frac (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868) (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125) := rfl
  have hBridge8 : q11EdgeS000G003082P06LogP6 = N3.frac (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481) (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087387823539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087387823538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186899451315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186899451314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12123804237 : Int) * 1 < (0 : Int) * 2186899451315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12123804236 rfl
  have hBridge16 : q11EdgeS000G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P06LogY) = N3.frac (12123804237) (2186899451315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12123804237) (2186899451315))
  have hInt18 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12123804237 : Int) * (192656351156272274728631718303585597489410571167686237478093091479177425764017114735038522460551677132842397715234531743967868 : Int) * (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) = (-2335727886433373653480613251581601519134292445355384443423493217155679871752543657765175170965456088580610673273199535406228637250256716 : Int) * 2186899451315 * 192654377434942550949139526692975161486785862584855615494340695413908704212308651470945578761260788677110189074893919658203125 := rfl
  have hBridge22 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0) = N3.frac (-2335727886433373653480613251581601519134292445355384443423493217155679871752543657765175170965456088580610673273199535406228637250256716) (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2335727886433373653480613251581601519134292445355384443423493217155679871752543657765175170965456088580610673273199535406228637250256716 : Int) * (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) = (-4671455772866747306961226503163203038268584890710768886846986434311359743505087315530350341930912177161221346546399070812457274500513432 : Int) * 1 * 421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) = N3.frac (-4671455772866747306961226503163203038268584890710768886846986434311359743505087315530350341930912177161221346546399070812457274500513432) (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26168245352004191423412766439735366608711797246517791452677778551073216961659580342060059007363588167951882420854050019299152145248659169357238827149051513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12123804237 : Int) * (10084792862708099411771422727768254870183436166418070278611071779517356711113367544329089609395377730694143519388717410481 : Int) * (26168245352004191423412766439735366608711797246517791452677778551073216961659580342060059007363588167951882420854050019299152145248659169357238827149051513671875 : Int) = (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 2186899451315 * 11965911526599459232537864303248178625652149829652759950478929982900413658316817621118082880122041816139007869168952724983299672006237004023681640625 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) = N3.frac (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997) (26168245352004191423412766439735366608711797246517791452677778551073216961659580342060059007363588167951882420854050019299152145248659169357238827149051513671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186899451315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12123804237 : Int) * (-12123804237 : Int) * (4782529210161848055229225 : Int) = (146986629177099152169 : Int) * 2186899451315 * 2186899451315 := rfl
  have hBridge37 : (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) = N3.frac (146986629177099152169) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P06LogY ^ 2) = (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogY) := pow_two q11EdgeS000G003082P06LogY
  have hBridge39 : (q11EdgeS000G003082P06LogY ^ 2) = N3.frac (146986629177099152169) (4782529210161848055229225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782529210161848055229225 - (146986629177099152169 : Int) * 1) * (4782529210161848055229225 : Int) = (4782382223532670956077056 : Int) * 1 * 4782529210161848055229225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2)) = N3.frac (4782382223532670956077056) (4782529210161848055229225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26168245352004191423412766439735366608711797246517791452677778551073216961659580342060059007363588167951882420854050019299152145248659169357238827149051513671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782529210161848055229225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26167441095091845200410895725806077253457784912929050631454371783785477986102915050061577603341202540805824792034437293725786819296740445607036348006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782382223532670956077056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 4782529210161848055229225 * (26167441095091845200410895725806077253457784912929050631454371783785477986102915050061577603341202540805824792034437293725786819296740445607036348006400000000000 : Int) = (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 26168245352004191423412766439735366608711797246517791452677778551073216961659580342060059007363588167951882420854050019299152145248659169357238827149051513671875 * (4782382223532670956077056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))) = N3.frac (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997) (26167441095091845200410895725806077253457784912929050631454371783785477986102915050061577603341202540805824792034437293725786819296740445607036348006400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26167441095091845200410895725806077253457784912929050631454371783785477986102915050061577603341202540805824792034437293725786819296740445607036348006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * (13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 : Int) = (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 1 * 26167441095091845200410895725806077253457784912929050631454371783785477986102915050061577603341202540805824792034437293725786819296740445607036348006400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2)))) = N3.frac (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997) (13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271846955885 : Int) * 1099511627776 - (1087387823539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087387823539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087387823539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087387823539 : Int) = (1 : Int) * 1099511627776 * (1087387823539 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) / q11EdgeS000G003082P06LogDown) = N3.frac (1) (1087387823539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4671455772866747306961226503163203038268584890710768886846986434311359743505087315530350341930912177161221346546399070812457274500513432 : Int) * 13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 - (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375) * (201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000 : Int) = (-2234068704617700688144910664247660991829079723771429814247238066054403074901743325457726218724096276488926520887635536745904135310413501281084461990071582024773 : Int) * 421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 * 13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) = N3.frac (-2234068704617700688144910664247660991829079723771429814247238066054403074901743325457726218724096276488926520887635536745904135310413501281084461990071582024773) (201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2234068704617700688144910664247660991829079723771429814247238066054403074901743325457726218724096276488926520887635536745904135310413501281084461990071582024773 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000) * (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Int) = (6710335401873719393437175886356775544599254894967069470224855438842164619780427526799536173197564689102258610098278743146120203701755091728200346342521412174661079640687 : Int) * 201489296432207208043163897088706794851624943829553689862198662735148180492992445885474147545727259564204850898665167161688558508584901431174179879649280000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogK : Rat) * L2.lo)) = N3.frac (6710335401873719393437175886356775544599254894967069470224855438842164619780427526799536173197564689102258610098278743146120203701755091728200346342521412174661079640687) (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4671455772866747306961226503163203038268584890710768886846986434311359743505087315530350341930912177161221346546399070812457274500513432 : Int) * 13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 + (122266054438167814942651582542434865949225828361638437557188682515623659109236630421275301928740355539605102151451023791185216007997 : Int) * 421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375) * (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) = (-11170343523088503440724553302409332575667555117688805359701220974091237806816397243481573986214437879622191519561781186703505923452881775081964646107834644892327 : Int) * 421315752305908781779219663396246177120375522509719733153070279288352482061400419171238453857226336135596437187681420342354106401318359375 * 13083720547545922600205447862903038626728892456464525315727185891892738993051457525030788801670601270402912396017218646862893409648370222803518174003200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) = N3.frac (-11170343523088503440724553302409332575667555117688805359701220974091237806816397243481573986214437879622191519561781186703505923452881775081964646107834644892327) (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087387823539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11170343523088503440724553302409332575667555117688805359701220974091237806816397243481573986214437879622191519561781186703505923452881775081964646107834644892327 : Int) * 1087387823539 + (1 : Int) * 1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000) * (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) = (-11170343522162020303473473722095246612563808240301522761599124028929876495311470490624413556492243661057382730071968850485798447261014889631741744450234644892327 : Int) * 1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 * 1087387823539 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) / q11EdgeS000G003082P06LogDown)) = N3.frac (-11170343522162020303473473722095246612563808240301522761599124028929876495311470490624413556492243661057382730071968850485798447261014889631741744450234644892327) (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11170343522162020303473473722095246612563808240301522761599124028929876495311470490624413556492243661057382730071968850485798447261014889631741744450234644892327 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000) * (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Int) = (6710335401882767080334231805119510841345323350670186269872269413651636371035390802681762329834217032371932639513267465129174368582461912554197644760910550576881869673873 : Int) * 1007446482161036040215819485443533974258124719147768449310993313675740902464962229427370737728636297821024254493325835808442792542924507155870899398246400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) / q11EdgeS000G003082P06LogDown)) + ((q11EdgeS000G003082P06LogK : Rat) * L2.hi)) = N3.frac (6710335401882767080334231805119510841345323350670186269872269413651636371035390802681762329834217032371932639513267465129174368582461912554197644760910550576881869673873) (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749932243313 : Int) * 9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 ≤ (6710335401873719393437175886356775544599254894967069470224855438842164619780427526799536173197564689102258610098278743146120203701755091728200346342521412174661079640687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4123641617982776989159512825813354429321444278907259338683510759029934256302749127920235001541027941222269926371900105319204458708965301930415140327827696845336568922112 rfl
  have hInt115 : (6710335401873719393437175886356775544599254894967069470224855438842164619780427526799536173197564689102258610098278743146120203701755091728200346342521412174661079640687 : Int) * 1099511627776 < ((749932243313 : Int)+1) * 9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5714702934371090591073099336721157038043054931520166924119158319834722994331647643831432359090185904686170058914485009997619687218031838263636611608172303154663431077887 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogK : Rat) * L2.lo))) = N3.frac (749932243313) 1099511627776 := root129_rdn_cert (749932243313 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749932243315 : Int)-1) * 9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 < (6710335401882767080334231805119510841345323350670186269872269413651636371035390802681762329834217032371932639513267465129174368582461912554197644760910550576881869673873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4233334013418449189837206718758966820417448045459635387573386365199319270036196306298530972753824314300984661355314505964629736600234604317835244815760359582392488296447 rfl
  have hInt119 : (6710335401882767080334231805119510841345323350670186269872269413651636371035390802681762329834217032371932639513267465129174368582461912554197644760910550576881869673873 : Int) * 1099511627776 ≤ (749932243315 : Int) * 9838344552353867580232612162534511467364499210427426262802669078864657250634396771751667360631213845908439985286385115316824145926997140194051751936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5605010538935418390395405443775544646947051164967790875229282713665337980598200465453136387877389531607455323931070609352194409326762535876216507120239640417607511703552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) / q11EdgeS000G003082P06LogDown)) + ((q11EdgeS000G003082P06LogK : Rat) * L2.hi))) = N3.frac (749932243315) 1099511627776 := root129_rup_cert (749932243315 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P06LogPositive.lo = N3.frac (749932243313) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082P06LogPositive.hi = N3.frac (749932243315) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749932243313 : Int) * 1099511627776 = (749932243313 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogK : Rat) * L2.lo))) = q11EdgeS000G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749932243315 : Int) * 1099511627776 = (749932243315 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P06LogY * q11EdgeS000G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P06LogY) * q11EdgeS000G003082P06LogP6) / ((1 : Rat) - (q11EdgeS000G003082P06LogY ^ 2))))) + ((q11EdgeS000G003082P06LogUp - q11EdgeS000G003082P06LogDown) / q11EdgeS000G003082P06LogDown)) + ((q11EdgeS000G003082P06LogK : Rat) * L2.hi))) = q11EdgeS000G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P06LogValue : QI := ⟨((749932243313 : Rat) / 1099511627776), ((749932243315 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P06LogValue_exact : logI q11EdgeS000G003082P06LogArgument = q11EdgeS000G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P06LogArgument q11EdgeS000G003082P06LogK q11EdgeS000G003082P06LogPositive q11EdgeS000G003082P06LogValue q11EdgeS000G003082P06LogK_exact q11EdgeS000G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06LogArgument = N3.frac (49449385910030941516026249556551642581611441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (49449385910030941516026249556551642581611441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49449385910030941516026249556551642581611440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P06LogPositive.lo = N3.frac (749932243313) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082P06LogPositive.hi = N3.frac (749932243315) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082P06LogValue.lo = N3.frac (749932243313) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082P06LogValue.hi = N3.frac (749932243315) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749932243313 : Int) * 1099511627776 = (749932243313 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082P06LogPositive.lo = q11EdgeS000G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749932243315 : Int) * 1099511627776 = (749932243315 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082P06LogPositive.hi = q11EdgeS000G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P06AtanMagnitude : Rat := ((7031958556020700270521 : Rat) / 30737215850000000000)
def q11EdgeS000G003082P06AtanReduced : Rat := ((30737215850000000000 : Rat) / 7031958556020700270521)
def q11EdgeS000G003082P06AtanRatio : Rat := ((30737215850000000000 : Rat) / 7031958556020700270521)
def q11EdgeS000G003082P06AtanDown : Rat := ((4806047413 : Rat) / 1099511627776)
def q11EdgeS000G003082P06AtanUp : Rat := ((2403023707 : Rat) / 549755813888)
def q11EdgeS000G003082P06AtanIndex : Nat := 0
theorem q11EdgeS000G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P06AtanArgument = q11EdgeS000G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P06AtanArgument = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (7031958556020700270521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031958556020700270521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P06AtanMagnitude = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031958556020700270521 : Int) * 30737215850000000000 = (7031958556020700270521 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P06AtanArgument = q11EdgeS000G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P06AtanMagnitude = q11EdgeS000G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P06AtanMagnitude = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (7031958556020700270521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7001221340170700270520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (7031958556020700270521 : Int) = (30737215850000000000 : Int) * 1 * (7031958556020700270521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P06AtanMagnitude) = N3.frac (30737215850000000000) (7031958556020700270521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P06AtanReduced = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hInt14 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 7031958556020700270521 = (30737215850000000000 : Int) * 7031958556020700270521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P06AtanMagnitude) = q11EdgeS000G003082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P06AtanIndex_exact : atIdx q11EdgeS000G003082P06AtanReduced = q11EdgeS000G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P06AtanReduced = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031958556020700270521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031958556020700270520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 7031958556020700270521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6786060829220700270520 rfl
  have hBridge13 : q11EdgeS000G003082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P06AtanIndex]
theorem q11EdgeS000G003082P06AtanRatio_exact : (q11EdgeS000G003082P06AtanReduced - (q11EdgeS000G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P06AtanReduced * ((q11EdgeS000G003082P06AtanIndex : Rat) / 4)) = q11EdgeS000G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P06AtanReduced = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 7031958556020700270521) * (7031958556020700270521 : Int) = (30737215850000000000 : Int) * 7031958556020700270521 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P06AtanReduced - ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (7031958556020700270521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031958556020700270521 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P06AtanReduced * ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P06AtanReduced * ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (7031958556020700270521 : Int) = (30737215850000000000 : Int) * 7031958556020700270521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P06AtanReduced - ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P06AtanReduced * ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (7031958556020700270521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P06AtanRatio = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hInt35 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031958556020700270521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 7031958556020700270521 = (30737215850000000000 : Int) * 7031958556020700270521 := rfl
  have hBridge38 : ((q11EdgeS000G003082P06AtanReduced - ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P06AtanReduced * ((q11EdgeS000G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P06AtanDown_exact : rdn q11EdgeS000G003082P06AtanRatio = q11EdgeS000G003082P06AtanDown := by
  have hBridge1 : q11EdgeS000G003082P06AtanRatio = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hInt2 : 0 < (7031958556020700270521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4806047413 : Int) * 7031958556020700270521 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6049265340014147787827 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((4806047413 : Int)+1) * 7031958556020700270521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982693216006552482693 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P06AtanRatio) = N3.frac (4806047413) 1099511627776 := root129_rdn_cert (4806047413 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4806047413 : Int) * 1099511627776 = (4806047413 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P06AtanRatio) = q11EdgeS000G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P06AtanUp_exact : rup q11EdgeS000G003082P06AtanRatio = q11EdgeS000G003082P06AtanUp := by
  have hBridge1 : q11EdgeS000G003082P06AtanRatio = N3.frac (30737215850000000000) (7031958556020700270521) := rfl
  have hInt2 : 0 < (7031958556020700270521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4806047414 : Int)-1) * 7031958556020700270521 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6049265340014147787826 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (4806047414 : Int) * 7031958556020700270521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982693216006552482694 rfl
  have hBridge5 : (rup q11EdgeS000G003082P06AtanRatio) = N3.frac (4806047414) 1099511627776 := root129_rup_cert (4806047414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P06AtanUp = N3.frac (2403023707) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4806047414 : Int) * 549755813888 = (2403023707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P06AtanRatio) = q11EdgeS000G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P06AtanH0 : Rat := ((8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082P06AtanH1 : Rat := ((2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082P06AtanH2 : Rat := ((1224408305979785727904760709466962543544989115876415074935520236095840832013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082P06AtanH3 : Rat := ((144686511990651036784384237687499913358792971326479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082P06AtanH4 : Rat := ((13297976132935296885834815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P06AtanP1 : Rat := ((23098091736003992569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082P06AtanP2 : Rat := ((533521841844855935146048635508607219761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082P06AtanP3 : Rat := ((12323336446094295992474070615511566703886113959514793956009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082P06AtanP4 : Rat := ((284645555725527469511574494935684528503087910333786268723159456463014148897121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082P06AtanP5 : Rat := ((6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082P06AtanP6 : Rat := ((151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082P06AtanH6_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 6 0 = q11EdgeS000G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P06AtanH5_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 5 1 = q11EdgeS000G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-23098091736003992569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH6)) = q11EdgeS000G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 5 0 q11EdgeS000G003082P06AtanH6 q11EdgeS000G003082P06AtanH5 q11EdgeS000G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0138fd6b42232181 : q11EdgeS000G003082P06AtanH4 = N3.frac (13297976132935296885834815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanH4_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 4 2 = q11EdgeS000G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH4 = N3.frac (13297976132935296885834815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0138fd6b42232181
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-23098091736003992569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-23098091736003992569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH5) = N3.frac (-23098091736003992569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-23098091736003992569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297976132935296885834815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH5)) = N3.frac (13297976132935296885834815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297976132935296885834815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297976132935296885834815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH5)) = q11EdgeS000G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 4 1 q11EdgeS000G003082P06AtanH5 q11EdgeS000G003082P06AtanH4 q11EdgeS000G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd47c416b8bcd6f2 : q11EdgeS000G003082P06AtanH3 = N3.frac (144686511990651036784384237687499913358792971326479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanH3_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 3 3 = q11EdgeS000G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH3 = N3.frac (144686511990651036784384237687499913358792971326479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd47c416b8bcd6f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH4 = N3.frac (13297976132935296885834815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0138fd6b42232181
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-23098091736003992569 : Int) * (13297976132935296885834815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-307157872621731111508678773157941020621489735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH4) = N3.frac (-307157872621731111508678773157941020621489735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-307157872621731111508678773157941020621489735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686511990651036784384237687499913358792971326479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH4)) = N3.frac (144686511990651036784384237687499913358792971326479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686511990651036784384237687499913358792971326479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686511990651036784384237687499913358792971326479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH4)) = q11EdgeS000G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 3 2 q11EdgeS000G003082P06AtanH4 q11EdgeS000G003082P06AtanH3 q11EdgeS000G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_19d9f75ffcc90629 : q11EdgeS000G003082P06AtanH2 = N3.frac (1224408305979785727904760709466962543544989115876415074935520236095840832013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanH2_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 2 4 = q11EdgeS000G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH2 = N3.frac (1224408305979785727904760709466962543544989115876415074935520236095840832013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19d9f75ffcc90629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH3 = N3.frac (144686511990651036784384237687499913358792971326479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd47c416b8bcd6f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-23098091736003992569 : Int) * (144686511990651036784384237687499913358792971326479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-3341982326922499292891709575997584691444931677772608550572279988934551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH3) = N3.frac (-3341982326922499292891709575997584691444931677772608550572279988934551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-3341982326922499292891709575997584691444931677772608550572279988934551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224408305979785727904760709466962543544989115876415074935520236095840832013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH3)) = N3.frac (1224408305979785727904760709466962543544989115876415074935520236095840832013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224408305979785727904760709466962543544989115876415074935520236095840832013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224408305979785727904760709466962543544989115876415074935520236095840832013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH3)) = q11EdgeS000G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 2 3 q11EdgeS000G003082P06AtanH3 q11EdgeS000G003082P06AtanH2 q11EdgeS000G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_399fdc12c96e7325 : q11EdgeS000G003082P06AtanH1 = N3.frac (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanH1_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 1 5 = q11EdgeS000G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH1 = N3.frac (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_399fdc12c96e7325
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH2 = N3.frac (1224408305979785727904760709466962543544989115876415074935520236095840832013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_19d9f75ffcc90629
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23098091736003992569 : Int) * (1224408305979785727904760709466962543544989115876415074935520236095840832013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-28281495373846336639413495345520219474639089042810488313323346280885430260984348479702829311397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH2) = N3.frac (-28281495373846336639413495345520219474639089042810488313323346280885430260984348479702829311397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-28281495373846336639413495345520219474639089042810488313323346280885430260984348479702829311397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH2)) = N3.frac (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH2)) = q11EdgeS000G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 1 4 q11EdgeS000G003082P06AtanH2 q11EdgeS000G003082P06AtanH1 q11EdgeS000G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ca5e7633502eabfb : q11EdgeS000G003082P06AtanH0 = N3.frac (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanH0_exact : hsum (-q11EdgeS000G003082P06AtanDown ^ 2) 0 6 = q11EdgeS000G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge8 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (-23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P06AtanH0 = N3.frac (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca5e7633502eabfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P06AtanH1 = N3.frac (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_399fdc12c96e7325
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-23098091736003992569 : Int) * (2467036744993277298829610657130487172146649084232891138800519733688382897846378850928041507582433883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-56983841051947407566082553455714946064406253404650121087103500443153707464221788027364243095917268331442577778465815427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH1) = N3.frac (-56983841051947407566082553455714946064406253404650121087103500443153707464221788027364243095917268331442577778465815427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-56983841051947407566082553455714946064406253404650121087103500443153707464221788027364243095917268331442577778465815427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH1)) = N3.frac (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P06AtanDown ^ 2)) * q11EdgeS000G003082P06AtanH1)) = q11EdgeS000G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P06AtanDown ^ 2) 0 5 q11EdgeS000G003082P06AtanH1 q11EdgeS000G003082P06AtanH0 q11EdgeS000G003082P06AtanH1_exact hBridge33
theorem q11EdgeS000G003082P06AtanP0_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a257bae28c03b5b8 : q11EdgeS000G003082P06AtanP1 = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP1_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP1 = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a257bae28c03b5b8
  have hBridge2 : q11EdgeS000G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP0 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23098091736003992569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (23098091736003992569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP0 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 0 q11EdgeS000G003082P06AtanP0 q11EdgeS000G003082P06AtanP1 q11EdgeS000G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_340bc6e002f4da30 : q11EdgeS000G003082P06AtanP2 = N3.frac (533521841844855935146048635508607219761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP2_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP2 = N3.frac (533521841844855935146048635508607219761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_340bc6e002f4da30
  have hBridge2 : q11EdgeS000G003082P06AtanP1 = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a257bae28c03b5b8
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23098091736003992569 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (533521841844855935146048635508607219761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP1 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (533521841844855935146048635508607219761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (533521841844855935146048635508607219761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (533521841844855935146048635508607219761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP1 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 1 q11EdgeS000G003082P06AtanP1 q11EdgeS000G003082P06AtanP2 q11EdgeS000G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db1d978ed4a90d69 : q11EdgeS000G003082P06AtanP3 = N3.frac (12323336446094295992474070615511566703886113959514793956009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP3_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP3 = N3.frac (12323336446094295992474070615511566703886113959514793956009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db1d978ed4a90d69
  have hBridge2 : q11EdgeS000G003082P06AtanP2 = N3.frac (533521841844855935146048635508607219761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_340bc6e002f4da30
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (533521841844855935146048635508607219761 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (12323336446094295992474070615511566703886113959514793956009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP2 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (12323336446094295992474070615511566703886113959514793956009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12323336446094295992474070615511566703886113959514793956009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (12323336446094295992474070615511566703886113959514793956009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP2 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 2 q11EdgeS000G003082P06AtanP2 q11EdgeS000G003082P06AtanP3 q11EdgeS000G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3a97355326f5bc6e : q11EdgeS000G003082P06AtanP4 = N3.frac (284645555725527469511574494935684528503087910333786268723159456463014148897121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP4_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP4 = N3.frac (284645555725527469511574494935684528503087910333786268723159456463014148897121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a97355326f5bc6e
  have hBridge2 : q11EdgeS000G003082P06AtanP3 = N3.frac (12323336446094295992474070615511566703886113959514793956009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db1d978ed4a90d69
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12323336446094295992474070615511566703886113959514793956009 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (284645555725527469511574494935684528503087910333786268723159456463014148897121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP3 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (284645555725527469511574494935684528503087910333786268723159456463014148897121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284645555725527469511574494935684528503087910333786268723159456463014148897121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (284645555725527469511574494935684528503087910333786268723159456463014148897121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP3 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 3 q11EdgeS000G003082P06AtanP3 q11EdgeS000G003082P06AtanP4 q11EdgeS000G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41314676461721d6 : q11EdgeS000G003082P06AtanP5 = N3.frac (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP5_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP5 = N3.frac (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41314676461721d6
  have hBridge2 : q11EdgeS000G003082P06AtanP4 = N3.frac (284645555725527469511574494935684528503087910333786268723159456463014148897121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a97355326f5bc6e
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284645555725527469511574494935684528503087910333786268723159456463014148897121 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP4 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP4 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 4 q11EdgeS000G003082P06AtanP4 q11EdgeS000G003082P06AtanP5 q11EdgeS000G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7642a5d1a906ceb3 : q11EdgeS000G003082P06AtanP6 = N3.frac (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanP6_exact : (q11EdgeS000G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P06AtanP6 = N3.frac (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7642a5d1a906ceb3
  have hBridge2 : q11EdgeS000G003082P06AtanP5 = N3.frac (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_41314676461721d6
  have hBridge3 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4806047413 : Int) * (4806047413 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (23098091736003992569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P06AtanDown ^ 2) = (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanDown) := pow_two q11EdgeS000G003082P06AtanDown
  have hBridge10 : (q11EdgeS000G003082P06AtanDown ^ 2) = N3.frac (23098091736003992569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6574769158394069994788068311305729016789902183204618660379758167847728658319595164229504029493849 : Int) * (23098091736003992569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P06AtanP5 * (q11EdgeS000G003082P06AtanDown ^ 2)) = N3.frac (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P06AtanP5 * (q11EdgeS000G003082P06AtanDown ^ 2)) = q11EdgeS000G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P06AtanDown ^ 2) 5 q11EdgeS000G003082P06AtanP5 q11EdgeS000G003082P06AtanP6 q11EdgeS000G003082P06AtanP5_exact hBridge19
def q11EdgeS000G003082P06AtanSeries : QI := ⟨((675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Rat) / (45045 * 2 ^ 520)), ((675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P06AtanShifted : QI := ⟨((675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Rat) / (45045 * 2 ^ 520)), ((675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P06AtanPositive : QI := ⟨((4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082P06AtanValue : QI := ⟨((1722302809373 : Rat) / 1099511627776), ((1722302809375 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f3cef0696a4a5576 : q11EdgeS000G003082P06AtanSeries.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a565ce966ca0359 : q11EdgeS000G003082P06AtanSeries.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanSeries_exact : atser q11EdgeS000G003082P06AtanRatio = q11EdgeS000G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P06AtanRatio q11EdgeS000G003082P06AtanDown q11EdgeS000G003082P06AtanUp q11EdgeS000G003082P06AtanH0 q11EdgeS000G003082P06AtanP6 q11EdgeS000G003082P06AtanSeries
    q11EdgeS000G003082P06AtanDown_exact q11EdgeS000G003082P06AtanUp_exact q11EdgeS000G003082P06AtanH0_exact q11EdgeS000G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06AtanDown = N3.frac (4806047413) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P06AtanUp = N3.frac (2403023707) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P06AtanH0 = N3.frac (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca5e7633502eabfb
  have hBridge7 : q11EdgeS000G003082P06AtanP6 = N3.frac (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7642a5d1a906ceb3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (4806047413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4806047413 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4806047413 : Int) * (8947438843730086315750193848436980429606366165899854821837147566912900856580890517603693784872581668657073048307791598732413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (43001815307884692608077920299529063887241304719953726083565998971260991558096072897365463474031049663280549107971685840831047577897569 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) = N3.frac (43001815307884692608077920299529063887241304719953726083565998971260991558096072897365463474031049663280549107971685840831047577897569) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4806047413 : Int) * (151864621163635993397543803986419355775279846469321796119318777839562375979790654347916688238775826476405396227208081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) = N3.frac (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat)) = N3.frac (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43001815307884692608077920299529063887241304719953726083565998971260991558096072897365463474031049663280549107971685840831047577897569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) - ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat))) = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43001815307884692608077920299529063887241304719953726083565998971260991558096072897365463474031049663280549107971685840831047577897569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (729868569669717815741950479703109831956910315474921202103765451558150486129806214610382201449496087123865060077013357902744453 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (675818062608018322490373460597051721349342695129959619950439898854705842219455401371931679171257888279414999784963924090914844478385837218812655775949205449517 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) + ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat))) = N3.frac (675818062608018322490373460597051721349342695129959619950439898854705842219455401371931679171257888279414999784963924090914844478385837218812655775949205449517) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2403023707 : Int) * 1099511627776 - (4806047413 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082P06AtanUp - q11EdgeS000G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((675818062608018322490373460597051721349342695129959619950439898854705842219455401371931679171257888279414999784963924090914844478385837218812655775949205449517 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) + ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P06AtanUp - q11EdgeS000G003082P06AtanDown)) = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P06AtanSeries.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3cef0696a4a5576
  have hBridge52 : q11EdgeS000G003082P06AtanSeries.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a565ce966ca0359
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) - ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat))) = q11EdgeS000G003082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanH0) + ((q11EdgeS000G003082P06AtanDown * q11EdgeS000G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P06AtanUp - q11EdgeS000G003082P06AtanDown)) = q11EdgeS000G003082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a7d031036c0ce40 : q11EdgeS000G003082P06AtanShifted.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e5176d870053e24 : q11EdgeS000G003082P06AtanShifted.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanShifted_exact : atanS q11EdgeS000G003082P06AtanReduced = q11EdgeS000G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P06AtanReduced q11EdgeS000G003082P06AtanRatio q11EdgeS000G003082P06AtanIndex q11EdgeS000G003082P06AtanSeries q11EdgeS000G003082P06AtanShifted
    q11EdgeS000G003082P06AtanIndex_exact q11EdgeS000G003082P06AtanRatio_exact q11EdgeS000G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06AtanSeries.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3cef0696a4a5576
  have hBridge5 : q11EdgeS000G003082P06AtanSeries.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a565ce966ca0359
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P06AtanSeries.lo) = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P06AtanSeries.hi) = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P06AtanShifted.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a7d031036c0ce40
  have hBridge17 : q11EdgeS000G003082P06AtanShifted.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e5176d870053e24
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P06AtanSeries.lo) = q11EdgeS000G003082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P06AtanSeries.hi) = q11EdgeS000G003082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61c6a653df0d1920 : q11EdgeS000G003082P06AtanPositive.lo = N3.frac (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f980e76a22387f9e : q11EdgeS000G003082P06AtanPositive.hi = N3.frac (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P06AtanPositive_exact : atanP q11EdgeS000G003082P06AtanMagnitude = q11EdgeS000G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P06AtanMagnitude q11EdgeS000G003082P06AtanReduced q11EdgeS000G003082P06AtanShifted q11EdgeS000G003082P06AtanPositive
    q11EdgeS000G003082P06AtanReduced_exact q11EdgeS000G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06AtanMagnitude = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (7031958556020700270521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7001221340170700270520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P06AtanShifted.lo = N3.frac (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a7d031036c0ce40
  have hBridge24 : q11EdgeS000G003082P06AtanShifted.hi = N3.frac (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e5176d870053e24
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (675818062748637485939357330659635768565375871372405223286783524345156567465780271347068021529577076691909995625858328203278605806711291283286196587571046427437 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P06AtanShifted.hi) = N3.frac (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (675818062608018322490373460591993732161531550666867903126097347719244453733214197441352584591959905410535442717713975434869836594617452352478953205683186390227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P06AtanShifted.lo) = N3.frac (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P06AtanPositive.lo = N3.frac (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61c6a653df0d1920
  have hBridge46 : q11EdgeS000G003082P06AtanPositive.hi = N3.frac (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f980e76a22387f9e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P06AtanShifted.hi) = q11EdgeS000G003082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P06AtanShifted.lo) = q11EdgeS000G003082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P06AtanValue_exact : atanI q11EdgeS000G003082P06AtanArgument = q11EdgeS000G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P06AtanArgument q11EdgeS000G003082P06AtanMagnitude q11EdgeS000G003082P06AtanPositive q11EdgeS000G003082P06AtanValue
    q11EdgeS000G003082P06AtanMagnitude_exact q11EdgeS000G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06AtanArgument = N3.frac (7031958556020700270521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (7031958556020700270521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031958556020700270521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P06AtanPositive.lo = N3.frac (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61c6a653df0d1920
  have hBridge10 : q11EdgeS000G003082P06AtanPositive.hi = N3.frac (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f980e76a22387f9e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722302809373 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 153243752459232064251119304032725915681685177833091175333903342381046475060034079934212314636351975520085958670003010717631137639594023285753972898218522560112748749737951232 rfl
  have hInt13 : (4619384389111963325548057521603894133666362639458511981970798661906919583953819216337397534954528688774738815295207781506342439508291800030759930638788421445361164702044436807 : Int) * 1099511627776 < ((1722302809373 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2795753846194402146443763293839258160550287641447105893511593851136760462120937226560125711540055079657147855060515857254572688782594127315989697607050315839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P06AtanPositive.lo) = N3.frac (1722302809373) 1099511627776 := root129_rdn_cert (1722302809373 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722302809375 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 153243768671517814373055510540747654309506605671968008835041339289906389578270079193625237812412000591040694734679008011193393897601900969718455279811028665878453218101428223 rfl
  have hInt17 : (4619384389114645423254319078163821126520142310640039896282025324721313582941932621378200441347159947042161039348440592553720780230922624635872247595413519685041521543340312249 : Int) * 1099511627776 ≤ (1722302809375 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2795753829982116396321827087331236421922466213608229060010455854227900547602701227300712788363995054586193118995839859961010432524586249632025215225457809734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082P06AtanPositive.hi) = N3.frac (1722302809375) 1099511627776 := root129_rup_cert (1722302809375 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P06AtanValue.lo = N3.frac (1722302809373) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P06AtanValue.hi = N3.frac (1722302809375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722302809373 : Int) * 1099511627776 = (1722302809373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P06AtanPositive.lo) = q11EdgeS000G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722302809375 : Int) * 1099511627776 = (1722302809375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P06AtanPositive.hi) = q11EdgeS000G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P06 : EV := ⟨⟨((-252099942157 : Rat) / 274877906944), ((-1008399768625 : Rat) / 1099511627776)⟩, ⟨((749932243313 : Rat) / 2199023255552), ((749932243315 : Rat) / 2199023255552)⟩, ⟨((1722302809373 : Rat) / 1099511627776), ((1722302809375 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P06AtU_exact : edge q11EdgeS000G003082P06U q11EdgeS000G003082Y = q11EdgeS000G003082P06 := by
  refine q11Edge082_exact q11EdgeS000G003082P06U q11EdgeS000G003082Y q11EdgeS000G003082P06LogArgument q11EdgeS000G003082P06AtanArgument q11EdgeS000G003082P06LogValue q11EdgeS000G003082P06AtanValue q11EdgeS000G003082P06
    q11EdgeS000G003082P06LogArgument_exact q11EdgeS000G003082P06AtanArgument_exact q11EdgeS000G003082P06LogValue_exact q11EdgeS000G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P06U = N3.frac (7031958556020700270521) (5000036031976438645000) := rfl
  have hBridge5 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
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
  have hInt17 : 0 < (5000036031976438645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000036031976438644999 rfl
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (7031958556020700270521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031958556020700270521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P06LogValue.lo = N3.frac (749932243313) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082P06LogValue.hi = N3.frac (749932243315) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749932243313 : Int) * (2199023255552 : Int) = (749932243313 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) = N3.frac (749932243313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749932243315 : Int) * (2199023255552 : Int) = (749932243315 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) = N3.frac (749932243315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P06AtanValue.lo = N3.frac (1722302809373) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P06AtanValue.hi = N3.frac (1722302809375) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749932243313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449091012239 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449091012239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031958556020700270521 : Int) * (-1449091012239 : Int) * (10995195512914132082086683607040000 : Int) = (-10189947941966733342846897021906519 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189947941966733342846897021906519) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1722302809373 : Int) * (8589996494464165689130221568 : Int) = (82716864391811412753203125 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.lo) = N3.frac (82716864391811412753203125) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189947941966733342846897021906519 : Int) * 8589996494464165689130221568 + (82716864391811412753203125 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-10084070355545214734522797021906519 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.lo)) = N3.frac (-10084070355545214734522797021906519) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749932243315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449091012237 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449091012237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031958556020700270521 : Int) * (-1449091012237 : Int) * (10995195512914132082086683607040000 : Int) = (-10189947941952669425734855621365477 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189947941952669425734855621365477) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1722302809375 : Int) * (8589996494464165689130221568 : Int) = (82716864391907466552734375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.hi) = N3.frac (82716864391907466552734375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189947941952669425734855621365477 : Int) * 8589996494464165689130221568 + (82716864391907466552734375 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-10084070355531027868547355621365477 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.hi)) = N3.frac (-10084070355531027868547355621365477) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1008399768628 : Int) * 10995195512914132082086683607040000 ≤ (-10084070355545214734522797021906519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9008456885023396642094635345248256 rfl
  have hInt80 : (-10084070355545214734522797021906519 : Int) * 1099511627776 < ((-1008399768628 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1986738627890735439992048261791743 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.lo))) = N3.frac (-1008399768628) 1099511627776 := root129_rdn_cert (-1008399768628 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1008399768625 : Int)-1) * 10995195512914132082086683607040000 < (-10084070355531027868547355621365477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616689960892656826903564646350847 rfl
  have hInt84 : (-10084070355531027868547355621365477 : Int) * 1099511627776 ≤ (-1008399768625 : Int) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8378505552021475255183118960689152 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.hi))) = N3.frac (-1008399768625) 1099511627776 := root129_rup_cert (-1008399768625 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P06.g.lo = N3.frac (-252099942157) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1008399768628 : Int) * 274877906944 = (-252099942157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.lo))) = q11EdgeS000G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P06.g.hi = N3.frac (-1008399768625) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1008399768625 : Int) * 1099511627776 = (-1008399768625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P06AtanValue.hi))) = q11EdgeS000G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P06.l.lo = N3.frac (749932243313) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749932243313 : Int) * 2199023255552 = (749932243313 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.lo) = q11EdgeS000G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P06.l.hi = N3.frac (749932243315) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749932243315 : Int) * 2199023255552 = (749932243315 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P06LogValue.hi) = q11EdgeS000G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P06.a.lo = N3.frac (1722302809373) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722302809373 : Int) * 1099511627776 = (1722302809373 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P06AtanValue.lo = q11EdgeS000G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P06.a.hi = N3.frac (1722302809375) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722302809375 : Int) * 1099511627776 = (1722302809375 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P06AtanValue.hi = q11EdgeS000G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P06_exact : edge (q11EdgeS000G003082X - pinnedEdge 6) q11EdgeS000G003082Y = q11EdgeS000G003082P06 := by
  rw [q11EdgeS000G003082P06U_exact]
  exact q11EdgeS000G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
