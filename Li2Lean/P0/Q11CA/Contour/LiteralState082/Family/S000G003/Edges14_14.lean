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
def q11EdgeS000G003082E0U : Rat := ((12031994587997138915521 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082E0LogArgument : Rat := ((144769838542030650129288230586500395974701441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082E0AtanArgument : Rat := ((12031994587997138915521 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082E0U_exact : q11EdgeS000G003082X = q11EdgeS000G003082E0U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082E0U = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031994587997138915521 : Int) * 5000036031976438645000 = (12031994587997138915521 : Int) * 5000036031976438645000 := rfl
  have hBridge6 : q11EdgeS000G003082X = q11EdgeS000G003082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G003082E0LogArgument_exact : q11EdgeS000G003082E0U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082E0LogArgument := by
  have hBridge1 : q11EdgeS000G003082E0U = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031994587997138915521 : Int) * (12031994587997138915521 : Int) * (25000360321062689776075068417449436025000000 : Int) = (144768893765592440638065730586500395974701441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082E0U * q11EdgeS000G003082E0U) = N3.frac (144768893765592440638065730586500395974701441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0U ^ 2) = (q11EdgeS000G003082E0U * q11EdgeS000G003082E0U) := pow_two q11EdgeS000G003082E0U
  have hBridge8 : (q11EdgeS000G003082E0U ^ 2) = N3.frac (144768893765592440638065730586500395974701441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144768893765592440638065730586500395974701441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082E0U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082E0LogArgument = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 = (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082E0U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082E0AtanArgument_exact : q11EdgeS000G003082E0U / q11EdgeS000G003082Y = q11EdgeS000G003082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G003082E0U = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031994587997138915521 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (12031994587997138915521 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082E0U / q11EdgeS000G003082Y) = N3.frac (12031994587997138915521) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082E0AtanArgument = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031994587997138915521 : Int) * 30737215850000000000 = (12031994587997138915521 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082E0U / q11EdgeS000G003082Y) = q11EdgeS000G003082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082E0LogK : Int := 3
def q11EdgeS000G003082E0LogDown : Rat := ((198967283351 : Rat) / 274877906944)
def q11EdgeS000G003082E0LogUp : Rat := ((795869133405 : Rat) / 1099511627776)
def q11EdgeS000G003082E0LogY : Rat := ((-75910623593 : Rat) / 473845190295)
theorem q11EdgeS000G003082E0LogK_exact : logRed q11EdgeS000G003082E0LogArgument = q11EdgeS000G003082E0LogK := by
  have hBridge1 : q11EdgeS000G003082E0LogArgument = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3836363943499874787028809084783973377948161 : Int) * 144769838542030650129288230586500395974701441 + (-22215271362350385781029386893506649745477166 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082E0LogArgument.num = (144769838542030650129288230586500395974701441 : Int) ∧ q11EdgeS000G003082E0LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (3836363943499874787028809084783973377948161) (-22215271362350385781029386893506649745477166) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144769838542030650129288230586500395974701441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144769838542030650129288230586500395974701441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144769838542030650129288230586500395974701441 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144769838542030650129288230586500395974701441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082E0LogArgument / pow2z (2 : Int)) = N3.frac (144769838542030650129288230586500395974701441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100001441284250759104300273669797744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100001441284250759104300273669797744099999999 rfl
  have hInt41 : (4 : Int) * 100001441284250759104300273669797744100000000 < (144769838542030650129288230586500395974701441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34303750489088913970663597080310211524104322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G003082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144769838542030650129288230586500395974701441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G003082E0LogDown_exact : rdn (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK) = q11EdgeS000G003082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogArgument = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200002882568501518208600547339595488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144769838542030650129288230586500395974701441 : Int) * 1 * (200002882568501518208600547339595488200000000 : Int) = (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK) = N3.frac (144769838542030650129288230586500395974701441) (200002882568501518208600547339595488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200002882568501518208600547339595488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795869133404 : Int) * 200002882568501518208600547339595488200000000 ≤ (144769838542030650129288230586500395974701441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121541752600003153677942659770231676722825216 rfl
  have hInt18 : (144769838542030650129288230586500395974701441 : Int) * 1099511627776 < ((795869133404 : Int)+1) * 200002882568501518208600547339595488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78461129968498364530657887569363811477174783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK)) = N3.frac (795869133404) 1099511627776 := root129_rdn_cert (795869133404 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082E0LogDown = N3.frac (198967283351) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795869133404 : Int) * 274877906944 = (198967283351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK)) = q11EdgeS000G003082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082E0LogUp_exact : rup (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK) = q11EdgeS000G003082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G003082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G003082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogArgument = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200002882568501518208600547339595488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144769838542030650129288230586500395974701441 : Int) * 1 * (200002882568501518208600547339595488200000000 : Int) = (144769838542030650129288230586500395974701441 : Int) * 25000360321062689776075068417449436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK) = N3.frac (144769838542030650129288230586500395974701441) (200002882568501518208600547339595488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200002882568501518208600547339595488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795869133405 : Int)-1) * 200002882568501518208600547339595488200000000 < (144769838542030650129288230586500395974701441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121541752600003153677942659770231676722825215 rfl
  have hInt18 : (144769838542030650129288230586500395974701441 : Int) * 1099511627776 ≤ (795869133405 : Int) * 200002882568501518208600547339595488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78461129968498364530657887569363811477174784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK)) = N3.frac (795869133405) 1099511627776 := root129_rup_cert (795869133405 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082E0LogUp = N3.frac (795869133405) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795869133405 : Int) * 1099511627776 = (795869133405 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082E0LogArgument / pow2z q11EdgeS000G003082E0LogK)) = q11EdgeS000G003082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082E0LogY_exact : logCoordinate q11EdgeS000G003082E0LogDown = q11EdgeS000G003082E0LogY := by
  have hBridge1 : q11EdgeS000G003082E0LogDown = N3.frac (198967283351) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198967283351 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-75910623593 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082E0LogDown - (1 : Rat)) = N3.frac (-75910623593) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198967283351 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (473845190295 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082E0LogDown + (1 : Rat)) = N3.frac (473845190295) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75910623593 : Int) * 274877906944 * (473845190295 : Int) = (-75910623593 : Int) * 274877906944 * (473845190295 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082E0LogDown - (1 : Rat)) / (q11EdgeS000G003082E0LogDown + (1 : Rat))) = N3.frac (-75910623593) (473845190295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082E0LogDown = ((q11EdgeS000G003082E0LogDown - (1 : Rat)) / (q11EdgeS000G003082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082E0LogDown = N3.frac (-75910623593) (473845190295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt23 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75910623593 : Int) * 473845190295 = (-75910623593 : Int) * 473845190295 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082E0LogDown = q11EdgeS000G003082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082E0LogH0 : Rat := ((2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908 : Rat) / 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625)
def q11EdgeS000G003082E0LogH1 : Rat := ((3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267 : Rat) / 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625)
def q11EdgeS000G003082E0LogH2 : Rat := ((8456076061952814933862559571284370713759533242438681592838239546963808 : Rat) / 41504032151469742556167233104857639098840883792282898770903300844015625)
def q11EdgeS000G003082E0LogH3 : Rat := ((188616396989063651411018355247250392381975871069 : Rat) / 1293943690952849816983577327327025096701010999375)
def q11EdgeS000G003082E0LogH4 : Rat := ((93395693073750205115708 : Rat) / 823273969340917461352425)
def q11EdgeS000G003082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082E0LogP1 : Rat := ((5762422774278128229649 : Rat) / 224529264365704762187025)
def q11EdgeS000G003082E0LogP2 : Rat := ((33205516229519239965320754564779686882663201 : Rat) / 50413390556604538324035480285468510261078350625)
def q11EdgeS000G003082E0LogP3 : Rat := ((191344222952643670890832610084889595606786505014531237684449446449 : Rat) / 11319281495855384333500154483142992481502059216077154210246354775640625)
def q11EdgeS000G003082E0LogP4 : Rat := ((1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401 : Rat) / 2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625)
def q11EdgeS000G003082E0LogP5 : Rat := ((6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249 : Rat) / 570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625)
def q11EdgeS000G003082E0LogP6 : Rat := ((36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601 : Rat) / 128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625)
theorem q11EdgeS000G003082E0LogH6_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 6 0 = q11EdgeS000G003082E0LogH6 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082E0LogH5_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 5 1 = q11EdgeS000G003082E0LogH5 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224529264365704762187025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH6)) = q11EdgeS000G003082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 5 0 q11EdgeS000G003082E0LogH6 q11EdgeS000G003082E0LogH5 q11EdgeS000G003082E0LogH6_exact hBridge32
theorem q11EdgeS000G003082E0LogH4_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 4 2 = q11EdgeS000G003082E0LogH4 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH4 = N3.frac (93395693073750205115708) (823273969340917461352425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2469821908022752384057275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (1 : Int) * (2469821908022752384057275 : Int) = (5762422774278128229649 : Int) * 224529264365704762187025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH5) = N3.frac (5762422774278128229649) (2469821908022752384057275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2469821908022752384057275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (823273969340917461352425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2469821908022752384057275 + (5762422774278128229649 : Int) * 9) * (823273969340917461352425 : Int) = (93395693073750205115708 : Int) * 9 * 2469821908022752384057275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH5)) = N3.frac (93395693073750205115708) (823273969340917461352425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (823273969340917461352425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (823273969340917461352425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93395693073750205115708 : Int) * 823273969340917461352425 = (93395693073750205115708 : Int) * 823273969340917461352425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH5)) = q11EdgeS000G003082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 4 1 q11EdgeS000G003082E0LogH5 q11EdgeS000G003082E0LogH4 q11EdgeS000G003082E0LogH5_exact hBridge32
theorem q11EdgeS000G003082E0LogH3_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 3 3 = q11EdgeS000G003082E0LogH3 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH3 = N3.frac (188616396989063651411018355247250392381975871069) (1293943690952849816983577327327025096701010999375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH4 = N3.frac (93395693073750205115708) (823273969340917461352425) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (823273969340917461352425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184849098707549973854796761046717870957287285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (93395693073750205115708 : Int) * (184849098707549973854796761046717870957287285625 : Int) = (538185468787668222317370600076074489241226492 : Int) * 224529264365704762187025 * 823273969340917461352425 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH4) = N3.frac (538185468787668222317370600076074489241226492) (184849098707549973854796761046717870957287285625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184849098707549973854796761046717870957287285625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1293943690952849816983577327327025096701010999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184849098707549973854796761046717870957287285625 + (538185468787668222317370600076074489241226492 : Int) * 7) * (1293943690952849816983577327327025096701010999375 : Int) = (188616396989063651411018355247250392381975871069 : Int) * 7 * 184849098707549973854796761046717870957287285625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH4)) = N3.frac (188616396989063651411018355247250392381975871069) (1293943690952849816983577327327025096701010999375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1293943690952849816983577327327025096701010999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1293943690952849816983577327327025096701010999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188616396989063651411018355247250392381975871069 : Int) * 1293943690952849816983577327327025096701010999375 = (188616396989063651411018355247250392381975871069 : Int) * 1293943690952849816983577327327025096701010999375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH4)) = q11EdgeS000G003082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 3 2 q11EdgeS000G003082E0LogH4 q11EdgeS000G003082E0LogH3 q11EdgeS000G003082E0LogH4_exact hBridge32
theorem q11EdgeS000G003082E0LogH2_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 2 4 = q11EdgeS000G003082E0LogH2 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH2 = N3.frac (8456076061952814933862559571284370713759533242438681592838239546963808) (41504032151469742556167233104857639098840883792282898770903300844015625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH3 = N3.frac (188616396989063651411018355247250392381975871069) (1293943690952849816983577327327025096701010999375) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1293943690952849816983577327327025096701010999375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (188616396989063651411018355247250392381975871069 : Int) * (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) = (155269631658866422629112950312842893991356483982101838657579378160683 : Int) * 224529264365704762187025 * 1293943690952849816983577327327025096701010999375 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH3) = N3.frac (155269631658866422629112950312842893991356483982101838657579378160683) (41504032151469742556167233104857639098840883792282898770903300844015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41504032151469742556167233104857639098840883792282898770903300844015625 + (155269631658866422629112950312842893991356483982101838657579378160683 : Int) * 5) * (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) = (8456076061952814933862559571284370713759533242438681592838239546963808 : Int) * 5 * 41504032151469742556167233104857639098840883792282898770903300844015625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH3)) = N3.frac (8456076061952814933862559571284370713759533242438681592838239546963808) (41504032151469742556167233104857639098840883792282898770903300844015625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8456076061952814933862559571284370713759533242438681592838239546963808 : Int) * 41504032151469742556167233104857639098840883792282898770903300844015625 = (8456076061952814933862559571284370713759533242438681592838239546963808 : Int) * 41504032151469742556167233104857639098840883792282898770903300844015625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH3)) = q11EdgeS000G003082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 2 3 q11EdgeS000G003082E0LogH3 q11EdgeS000G003082E0LogH2 q11EdgeS000G003082E0LogH3_exact hBridge32
theorem q11EdgeS000G003082E0LogH1_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 1 5 = q11EdgeS000G003082E0LogH1 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH1 = N3.frac (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267) (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH2 = N3.frac (8456076061952814933862559571284370713759533242438681592838239546963808) (41504032151469742556167233104857639098840883792282898770903300844015625) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41504032151469742556167233104857639098840883792282898770903300844015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (8456076061952814933862559571284370713759533242438681592838239546963808 : Int) * (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) = (48727485280425009153185141122828056946271691959599683614921702090345392775390215712115543392 : Int) * 224529264365704762187025 * 41504032151469742556167233104857639098840883792282898770903300844015625 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH2) = N3.frac (48727485280425009153185141122828056946271691959599683614921702090345392775390215712115543392) (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 + (48727485280425009153185141122828056946271691959599683614921702090345392775390215712115543392 : Int) * 3) * (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) = (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267 : Int) * 3 * 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH2)) = N3.frac (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267) (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267 : Int) * 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 = (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267 : Int) * 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH2)) = q11EdgeS000G003082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 1 4 q11EdgeS000G003082E0LogH2 q11EdgeS000G003082E0LogH1 q11EdgeS000G003082E0LogH2_exact hBridge32
theorem q11EdgeS000G003082E0LogH0_exact : hsum (q11EdgeS000G003082E0LogY ^ 2) 0 6 = q11EdgeS000G003082E0LogH0 := by
  have hBridge1 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt2 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge6 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge8 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E0LogH0 = N3.frac (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908) (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E0LogH1 = N3.frac (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267) (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625) := rfl
  have hInt19 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5762422774278128229649 : Int) * (3155017421007111683207048232717214306285614229609702342416459694294478855626497917464872965267 : Int) * (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) = (18180544240055625789090229768615328468063427761135567447939663043585721155575876787653617648629762226632391776601283 : Int) * 224529264365704762187025 * 9318869807180060022161589274783158748018027612950307976404613976612400388553323105258272265625 := rfl
  have hBridge23 : ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH1) = N3.frac (18180544240055625789090229768615328468063427761135567447939663043585721155575876787653617648629762226632391776601283) (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 + (18180544240055625789090229768615328468063427761135567447939663043585721155575876787653617648629762226632391776601283 : Int) * 1) * (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) = (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908 : Int) * 1 * 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH1)) = N3.frac (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908) (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908 : Int) * 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 = (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908 : Int) * 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082E0LogY ^ 2) * q11EdgeS000G003082E0LogH1)) = q11EdgeS000G003082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 0 5 q11EdgeS000G003082E0LogH1 q11EdgeS000G003082E0LogH0 q11EdgeS000G003082E0LogH1_exact hBridge32
theorem q11EdgeS000G003082E0LogP0_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082E0LogP0 := by
  have hBridge1 : q11EdgeS000G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082E0LogP1_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082E0LogP1 := by
  have hBridge1 : q11EdgeS000G003082E0LogP1 = N3.frac (5762422774278128229649) (224529264365704762187025) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5762422774278128229649 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 1 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP0 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5762422774278128229649 : Int) * 224529264365704762187025 = (5762422774278128229649 : Int) * 224529264365704762187025 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP0 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 0 q11EdgeS000G003082E0LogP0 q11EdgeS000G003082E0LogP1 q11EdgeS000G003082E0LogP0_exact hBridge19
theorem q11EdgeS000G003082E0LogP2_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082E0LogP2 := by
  have hBridge1 : q11EdgeS000G003082E0LogP2 = N3.frac (33205516229519239965320754564779686882663201) (50413390556604538324035480285468510261078350625) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP1 = N3.frac (5762422774278128229649) (224529264365704762187025) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50413390556604538324035480285468510261078350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5762422774278128229649 : Int) * (5762422774278128229649 : Int) * (50413390556604538324035480285468510261078350625 : Int) = (33205516229519239965320754564779686882663201 : Int) * 224529264365704762187025 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP1 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (33205516229519239965320754564779686882663201) (50413390556604538324035480285468510261078350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50413390556604538324035480285468510261078350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50413390556604538324035480285468510261078350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33205516229519239965320754564779686882663201 : Int) * 50413390556604538324035480285468510261078350625 = (33205516229519239965320754564779686882663201 : Int) * 50413390556604538324035480285468510261078350625 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP1 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 1 q11EdgeS000G003082E0LogP1 q11EdgeS000G003082E0LogP2 q11EdgeS000G003082E0LogP1_exact hBridge19
theorem q11EdgeS000G003082E0LogP3_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082E0LogP3 := by
  have hBridge1 : q11EdgeS000G003082E0LogP3 = N3.frac (191344222952643670890832610084889595606786505014531237684449446449) (11319281495855384333500154483142992481502059216077154210246354775640625) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP2 = N3.frac (33205516229519239965320754564779686882663201) (50413390556604538324035480285468510261078350625) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (50413390556604538324035480285468510261078350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11319281495855384333500154483142992481502059216077154210246354775640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33205516229519239965320754564779686882663201 : Int) * (5762422774278128229649 : Int) * (11319281495855384333500154483142992481502059216077154210246354775640625 : Int) = (191344222952643670890832610084889595606786505014531237684449446449 : Int) * 50413390556604538324035480285468510261078350625 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP2 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (191344222952643670890832610084889595606786505014531237684449446449) (11319281495855384333500154483142992481502059216077154210246354775640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11319281495855384333500154483142992481502059216077154210246354775640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11319281495855384333500154483142992481502059216077154210246354775640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191344222952643670890832610084889595606786505014531237684449446449 : Int) * 11319281495855384333500154483142992481502059216077154210246354775640625 = (191344222952643670890832610084889595606786505014531237684449446449 : Int) * 11319281495855384333500154483142992481502059216077154210246354775640625 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP2 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 2 q11EdgeS000G003082E0LogP2 q11EdgeS000G003082E0LogP3 q11EdgeS000G003082E0LogP2_exact hBridge19
theorem q11EdgeS000G003082E0LogP4_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082E0LogP4 := by
  have hBridge1 : q11EdgeS000G003082E0LogP4 = N3.frac (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401) (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP3 = N3.frac (191344222952643670890832610084889595606786505014531237684449446449) (11319281495855384333500154483142992481502059216077154210246354775640625) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (11319281495855384333500154483142992481502059216077154210246354775640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191344222952643670890832610084889595606786505014531237684449446449 : Int) * (5762422774278128229649 : Int) * (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 : Int) = (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401 : Int) * 11319281495855384333500154483142992481502059216077154210246354775640625 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP3 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401) (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401 : Int) * 2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 = (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401 : Int) * 2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP3 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 3 q11EdgeS000G003082E0LogP3 q11EdgeS000G003082E0LogP4 q11EdgeS000G003082E0LogP3_exact hBridge19
theorem q11EdgeS000G003082E0LogP5_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082E0LogP5 := by
  have hBridge1 : q11EdgeS000G003082E0LogP5 = N3.frac (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249) (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP4 = N3.frac (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401) (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1102606308068865642631677035924221747586705152283335063536874150026195788164098399566401 : Int) * (5762422774278128229649 : Int) * (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 : Int) = (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249 : Int) * 2541509947412743642407706165849952385823098439895538539019440175439745560514542665070437890625 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP4 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249) (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249 : Int) * 570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 = (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249 : Int) * 570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP4 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 4 q11EdgeS000G003082E0LogP4 q11EdgeS000G003082E0LogP5 q11EdgeS000G003082E0LogP4_exact hBridge19
theorem q11EdgeS000G003082E0LogP6_exact : (q11EdgeS000G003082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082E0LogP6 := by
  have hBridge1 : q11EdgeS000G003082E0LogP6 = N3.frac (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601) (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625) := rfl
  have hBridge2 : q11EdgeS000G003082E0LogP5 = N3.frac (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249) (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625) := rfl
  have hBridge3 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hInt4 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge8 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge10 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge9.trans hBridge8
  have hInt11 : (570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6353683700678757279909934550783340571889240878315023312931131522149841046077777728374721763388011339352423249 : Int) * (5762422774278128229649 : Int) * (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 : Int) = (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601 : Int) * 570643358870704325165017280775143413693294937546149239072804396278912125042138920245009764063406293961596302744140625 * 224529264365704762187025 := rfl
  have hBridge15 : (q11EdgeS000G003082E0LogP5 * (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601) (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601 : Int) * 128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 = (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601 : Int) * 128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 := rfl
  have hBridge19 : (q11EdgeS000G003082E0LogP5 * (q11EdgeS000G003082E0LogY ^ 2)) = q11EdgeS000G003082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0LogY ^ 2) 5 q11EdgeS000G003082E0LogP5 q11EdgeS000G003082E0LogP6 q11EdgeS000G003082E0LogP5_exact hBridge19
def q11EdgeS000G003082E0LogPositive : QI := ⟨((1931022709395 : Rat) / 1099511627776), ((482755677401 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082E0LogPositive_exact : logPos q11EdgeS000G003082E0LogArgument q11EdgeS000G003082E0LogK = q11EdgeS000G003082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082E0LogArgument q11EdgeS000G003082E0LogK q11EdgeS000G003082E0LogDown q11EdgeS000G003082E0LogUp q11EdgeS000G003082E0LogY q11EdgeS000G003082E0LogH0 q11EdgeS000G003082E0LogP6 q11EdgeS000G003082E0LogPositive
    q11EdgeS000G003082E0LogDown_exact q11EdgeS000G003082E0LogUp_exact q11EdgeS000G003082E0LogY_exact q11EdgeS000G003082E0LogH0_exact q11EdgeS000G003082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0LogDown = N3.frac (198967283351) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G003082E0LogUp = N3.frac (795869133405) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082E0LogY = N3.frac (-75910623593) (473845190295) := rfl
  have hBridge7 : q11EdgeS000G003082E0LogH0 = N3.frac (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908) (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625) := rfl
  have hBridge8 : q11EdgeS000G003082E0LogP6 = N3.frac (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601) (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198967283351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198967283350 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (473845190295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473845190294 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75910623593 : Int) * 1 < (0 : Int) * 473845190295 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75910623592 rfl
  have hBridge16 : q11EdgeS000G003082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082E0LogY) = N3.frac (75910623593) (473845190295) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75910623593) (473845190295))
  have hInt18 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75910623593 : Int) * (2110539526765971484727486925944141178676811532097016110714889116066263512976751917686022752547786173419152168505116908 : Int) * (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) = (-160212371594480009978119608216174367158186798010418227938934761830438618379528085783204592725888777955871082080581639097648010444 : Int) * 473845190295 * 2092358982525915858938396696175525850208748104335880543266949453022677791821176040898369134899156411192519776728515625 := rfl
  have hBridge22 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0) = N3.frac (-160212371594480009978119608216174367158186798010418227938934761830438618379528085783204592725888777955871082080581639097648010444) (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-160212371594480009978119608216174367158186798010418227938934761830438618379528085783204592725888777955871082080581639097648010444 : Int) * (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) = (-320424743188960019956239216432348734316373596020836455877869523660877236759056171566409185451777555911742164161163278195296020888 : Int) * 1 * 991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) = N3.frac (-320424743188960019956239216432348734316373596020836455877869523660877236759056171566409185451777555911742164161163278195296020888) (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60711952149121602663404128367770178631431341756411043062959329480567567827826161407833652187721343000860412992629256493536030187453105974743626708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75910623593 : Int) * (36612611657351009007190789106206102102029574442196042865571560244971228023712483677948849250013498098588705200209499570342518709601 : Int) * (60711952149121602663404128367770178631431341756411043062959329480567567827826161407833652187721343000860412992629256493536030187453105974743626708984375 : Int) = (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 473845190295 * 128126133582414107140334096799361031976751388619708017760284670698638072007711907269879935983114573529471964886749250007043442680879150390625 := rfl
  have hBridge32 : ((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) = N3.frac (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393) (60711952149121602663404128367770178631431341756411043062959329480567567827826161407833652187721343000860412992629256493536030187453105974743626708984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (473845190295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75910623593 : Int) * (-75910623593 : Int) * (224529264365704762187025 : Int) = (5762422774278128229649 : Int) * 473845190295 * 473845190295 := rfl
  have hBridge37 : (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) = N3.frac (5762422774278128229649) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082E0LogY ^ 2) = (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogY) := pow_two q11EdgeS000G003082E0LogY
  have hBridge39 : (q11EdgeS000G003082E0LogY ^ 2) = N3.frac (5762422774278128229649) (224529264365704762187025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 224529264365704762187025 - (5762422774278128229649 : Int) * 1) * (224529264365704762187025 : Int) = (218766841591426633957376 : Int) * 1 * 224529264365704762187025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2)) = N3.frac (218766841591426633957376) (224529264365704762187025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (60711952149121602663404128367770178631431341756411043062959329480567567827826161407833652187721343000860412992629256493536030187453105974743626708984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (224529264365704762187025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (59153812559953559039737055866217263714856875271044896714122804448117398484814414907130832801728169284049423156705051200684803201686748056780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (218766841591426633957376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 224529264365704762187025 * (59153812559953559039737055866217263714856875271044896714122804448117398484814414907130832801728169284049423156705051200684803201686748056780800000000000 : Int) = (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 60711952149121602663404128367770178631431341756411043062959329480567567827826161407833652187721343000860412992629256493536030187453105974743626708984375 * (218766841591426633957376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))) = N3.frac (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393) (59153812559953559039737055866217263714856875271044896714122804448117398484814414907130832801728169284049423156705051200684803201686748056780800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (59153812559953559039737055866217263714856875271044896714122804448117398484814414907130832801728169284049423156705051200684803201686748056780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * (29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 : Int) = (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 1 * 59153812559953559039737055866217263714856875271044896714122804448117398484814414907130832801728169284049423156705051200684803201686748056780800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2)))) = N3.frac (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393) (29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G003082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G003082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795869133405 : Int) * 274877906944 - (198967283351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795869133404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198967283351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (795869133404 : Int) = (1 : Int) * 1099511627776 * (198967283351 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) / q11EdgeS000G003082E0LogDown) = N3.frac (1) (795869133404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-320424743188960019956239216432348734316373596020836455877869523660877236759056171566409185451777555911742164161163278195296020888 : Int) * 29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 - (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375) * (65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000 : Int) = (-21029492716672262683619287318339561168643715837373941682922753334524677603591454628244362111699773576323400654220516872499326466114327012141949508977031 : Int) * 991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 * 29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) = N3.frac (-21029492716672262683619287318339561168643715837373941682922753334524677603591454628244362111699773576323400654220516872499326466114327012141949508977031) (65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21029492716672262683619287318339561168643715837373941682922753334524677603591454628244362111699773576323400654220516872499326466114327012141949508977031 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000) * (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Int) = (5579984960343193123174726863993613189850244637992830718177191979646973438159766616884017352420083556995828241125467243249502545448459935684225528070063925054581 : Int) * 65069193815948914943710761452838990086342562798149386385535084892929138333295856397843916081900986212454365472375556320753283521855422862458880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogK : Rat) * L2.lo)) = N3.frac (5579984960343193123174726863993613189850244637992830718177191979646973438159766616884017352420083556995828241125467243249502545448459935684225528070063925054581) (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-320424743188960019956239216432348734316373596020836455877869523660877236759056171566409185451777555911742164161163278195296020888 : Int) * 29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 + (2779286182277856336223612622177856316946893106835516746282495808561733761623011626931931329725275004331188404974345026627166163848081586216393 : Int) * 991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375) * (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) = (-105147463522217017407983597194778328155305740214038060064232398254408480229599130385515554765996378627660953175816439453061041744773979456051952648124509 : Int) * 991454240240445179947822959181491345213855910972755830620715644551676921215975555710182425481445295296488801484474398881005859375 * 29576906279976779519868527933108631857428437635522448357061402224058699242407207453565416400864084642024711578352525600342401600843374028390400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) = N3.frac (-105147463522217017407983597194778328155305740214038060064232398254408480229599130385515554765996378627660953175816439453061041744773979456051952648124509) (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795869133404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-105147463522217017407983597194778328155305740214038060064232398254408480229599130385515554765996378627660953175816439453061041744773979456051952648124509 : Int) * 795869133404 + (1 : Int) * 325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000) * (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) = (-105147463521808224108401526229240081634081825181442806566918707965815588478546489141491818743803355308783823774397737178564460580459434256538352648124509 : Int) * 325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 * 795869133404 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) / q11EdgeS000G003082E0LogDown)) = N3.frac (-105147463521808224108401526229240081634081825181442806566918707965815588478546489141491818743803355308783823774397737178564460580459434256538352648124509) (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-105147463521808224108401526229240081634081825181442806566918707965815588478546489141491818743803355308783823774397737178564460580459434256538352648124509 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000) * (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Int) = (5579984960944297510974247843189872544667553382399271017972018123678028519558143670332493220483510807179430177042785231307305155137891909795384650624638899106699 : Int) * 325345969079744574718553807264194950431712813990746931927675424464645691666479281989219580409504931062271827361877781603766417609277114312294400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) / q11EdgeS000G003082E0LogDown)) + ((q11EdgeS000G003082E0LogK : Rat) * L2.hi)) = N3.frac (5579984960944297510974247843189872544667553382399271017972018123678028519558143670332493220483510807179430177042785231307305155137891909795384650624638899106699) (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931022709395 : Int) * 3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 ≤ (5579984960343193123174726863993613189850244637992830718177191979646973438159766616884017352420083556995828241125467243249502545448459935684225528070063925054581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2481911592535385912188736852799689890611955669970360315480090587347104700213029626900811518125733244387099176981054841071567012363308705089166013138024955641856 rfl
  have hInt115 : (5579984960343193123174726863993613189850244637992830718177191979646973438159766616884017352420083556995828241125467243249502545448459935684225528070063925054581 : Int) * 1099511627776 < ((1931022709395 : Int)+1) * 3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 695295136758994700297140171264713922197739779158027691626114729690450882467432111275160946810838348017899137099782869902714409602288114366833986861975044358143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogK : Rat) * L2.lo))) = N3.frac (1931022709395) 1099511627776 := root129_rdn_cert (1931022709395 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931022709604 : Int)-1) * 3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 < (5579984960944297510974247843189872544667553382399271017972018123678028519558143670332493220483510807179430177042785231307305155137891909795384650624638899106699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2544175792051485104266871232850381488079211216440387283896183486581275864417243926972047474046601447422590645806687115749170923300827864373771129015249796071423 rfl
  have hInt119 : (5579984960944297510974247843189872544667553382399271017972018123678028519558143670332493220483510807179430177042785231307305155137891909795384650624638899106699 : Int) * 1099511627776 ≤ (1931022709604 : Int) * 3177206729294380612485877024064403812809695449128388007106205317037555582680461738175972464936571592404998314080837710974281421965596819456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 633030937242895508219005791214022324730484232688000723210021830456279718263217811203924990889970144982407668274150595225110498664768955082228870984750203928576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) / q11EdgeS000G003082E0LogDown)) + ((q11EdgeS000G003082E0LogK : Rat) * L2.hi))) = N3.frac (1931022709604) 1099511627776 := root129_rup_cert (1931022709604 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082E0LogPositive.lo = N3.frac (1931022709395) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082E0LogPositive.hi = N3.frac (482755677401) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931022709395 : Int) * 1099511627776 = (1931022709395 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogK : Rat) * L2.lo))) = q11EdgeS000G003082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931022709604 : Int) * 274877906944 = (482755677401 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082E0LogY * q11EdgeS000G003082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082E0LogY) * q11EdgeS000G003082E0LogP6) / ((1 : Rat) - (q11EdgeS000G003082E0LogY ^ 2))))) + ((q11EdgeS000G003082E0LogUp - q11EdgeS000G003082E0LogDown) / q11EdgeS000G003082E0LogDown)) + ((q11EdgeS000G003082E0LogK : Rat) * L2.hi))) = q11EdgeS000G003082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082E0LogValue : QI := ⟨((1931022709395 : Rat) / 1099511627776), ((482755677401 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082E0LogValue_exact : logI q11EdgeS000G003082E0LogArgument = q11EdgeS000G003082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082E0LogArgument q11EdgeS000G003082E0LogK q11EdgeS000G003082E0LogPositive q11EdgeS000G003082E0LogValue q11EdgeS000G003082E0LogK_exact q11EdgeS000G003082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0LogArgument = N3.frac (144769838542030650129288230586500395974701441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (144769838542030650129288230586500395974701441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144769838542030650129288230586500395974701440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082E0LogPositive.lo = N3.frac (1931022709395) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082E0LogPositive.hi = N3.frac (482755677401) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G003082E0LogValue.lo = N3.frac (1931022709395) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082E0LogValue.hi = N3.frac (482755677401) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1931022709395 : Int) * 1099511627776 = (1931022709395 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082E0LogPositive.lo = q11EdgeS000G003082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482755677401 : Int) * 274877906944 = (482755677401 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G003082E0LogPositive.hi = q11EdgeS000G003082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082E0AtanMagnitude : Rat := ((12031994587997138915521 : Rat) / 30737215850000000000)
def q11EdgeS000G003082E0AtanReduced : Rat := ((30737215850000000000 : Rat) / 12031994587997138915521)
def q11EdgeS000G003082E0AtanRatio : Rat := ((30737215850000000000 : Rat) / 12031994587997138915521)
def q11EdgeS000G003082E0AtanDown : Rat := ((2808838217 : Rat) / 1099511627776)
def q11EdgeS000G003082E0AtanUp : Rat := ((1404419109 : Rat) / 549755813888)
def q11EdgeS000G003082E0AtanIndex : Nat := 0
theorem q11EdgeS000G003082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082E0AtanArgument = q11EdgeS000G003082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082E0AtanArgument = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (12031994587997138915521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031994587997138915521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082E0AtanMagnitude = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031994587997138915521 : Int) * 30737215850000000000 = (12031994587997138915521 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082E0AtanArgument = q11EdgeS000G003082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082E0AtanMagnitude = q11EdgeS000G003082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G003082E0AtanMagnitude = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (12031994587997138915521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12001257372147138915520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (12031994587997138915521 : Int) = (30737215850000000000 : Int) * 1 * (12031994587997138915521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082E0AtanMagnitude) = N3.frac (30737215850000000000) (12031994587997138915521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082E0AtanReduced = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hInt14 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 12031994587997138915521 = (30737215850000000000 : Int) * 12031994587997138915521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082E0AtanMagnitude) = q11EdgeS000G003082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082E0AtanIndex_exact : atIdx q11EdgeS000G003082E0AtanReduced = q11EdgeS000G003082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G003082E0AtanReduced = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031994587997138915521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031994587997138915520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 12031994587997138915521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11786096861197138915520 rfl
  have hBridge13 : q11EdgeS000G003082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082E0AtanIndex]
theorem q11EdgeS000G003082E0AtanRatio_exact : (q11EdgeS000G003082E0AtanReduced - (q11EdgeS000G003082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082E0AtanReduced * ((q11EdgeS000G003082E0AtanIndex : Rat) / 4)) = q11EdgeS000G003082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G003082E0AtanReduced = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 12031994587997138915521) * (12031994587997138915521 : Int) = (30737215850000000000 : Int) * 12031994587997138915521 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082E0AtanReduced - ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (12031994587997138915521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031994587997138915521 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082E0AtanReduced * ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082E0AtanReduced * ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (12031994587997138915521 : Int) = (30737215850000000000 : Int) * 12031994587997138915521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082E0AtanReduced - ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082E0AtanReduced * ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (12031994587997138915521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082E0AtanRatio = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hInt35 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031994587997138915521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 12031994587997138915521 = (30737215850000000000 : Int) * 12031994587997138915521 := rfl
  have hBridge38 : ((q11EdgeS000G003082E0AtanReduced - ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082E0AtanReduced * ((q11EdgeS000G003082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082E0AtanDown_exact : rdn q11EdgeS000G003082E0AtanRatio = q11EdgeS000G003082E0AtanDown := by
  have hBridge1 : q11EdgeS000G003082E0AtanRatio = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hInt2 : 0 < (12031994587997138915521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2808838217 : Int) * 12031994587997138915521 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7032234177026680733943 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((2808838217 : Int)+1) * 12031994587997138915521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4999760410970458181577 rfl
  have hBridge5 : (rdn q11EdgeS000G003082E0AtanRatio) = N3.frac (2808838217) 1099511627776 := root129_rdn_cert (2808838217 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2808838217 : Int) * 1099511627776 = (2808838217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082E0AtanRatio) = q11EdgeS000G003082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082E0AtanUp_exact : rup q11EdgeS000G003082E0AtanRatio = q11EdgeS000G003082E0AtanUp := by
  have hBridge1 : q11EdgeS000G003082E0AtanRatio = N3.frac (30737215850000000000) (12031994587997138915521) := rfl
  have hInt2 : 0 < (12031994587997138915521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2808838218 : Int)-1) * 12031994587997138915521 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7032234177026680733942 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (2808838218 : Int) * 12031994587997138915521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4999760410970458181578 rfl
  have hBridge5 : (rup q11EdgeS000G003082E0AtanRatio) = N3.frac (2808838218) 1099511627776 := root129_rup_cert (2808838218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082E0AtanUp = N3.frac (1404419109) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2808838218 : Int) * 549755813888 = (1404419109 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082E0AtanRatio) = q11EdgeS000G003082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082E0AtanH0 : Rat := ((8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082E0AtanH1 : Rat := ((2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082E0AtanH2 : Rat := ((1224419308262211971715076382414168660332812137527219289182162858770656653813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082E0AtanH3 : Rat := ((144687927680806980385538383775683173120865136047519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082E0AtanH4 : Rat := ((13298113009611757404116135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082E0AtanP1 : Rat := ((7889572129279739089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082E0AtanP2 : Rat := ((62245348383107636081010754919914549921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082E0AtanP3 : Rat := ((491089165780673677082995391271652938898799915961745561969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082E0AtanP4 : Rat := ((3874483395334440405411202087045760202642442513171052967584480024356001106241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082E0AtanP5 : Rat := ((30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082E0AtanP6 : Rat := ((241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082E0AtanH6_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 6 0 = q11EdgeS000G003082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082E0AtanH5_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 5 1 = q11EdgeS000G003082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7889572129279739089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH6)) = q11EdgeS000G003082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 5 0 q11EdgeS000G003082E0AtanH6 q11EdgeS000G003082E0AtanH5 q11EdgeS000G003082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_789bad4b1656c417 : q11EdgeS000G003082E0AtanH4 = N3.frac (13298113009611757404116135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanH4_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 4 2 = q11EdgeS000G003082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH4 = N3.frac (13298113009611757404116135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_789bad4b1656c417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7889572129279739089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7889572129279739089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH5) = N3.frac (-7889572129279739089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7889572129279739089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298113009611757404116135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH5)) = N3.frac (13298113009611757404116135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298113009611757404116135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298113009611757404116135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH5)) = q11EdgeS000G003082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 4 1 q11EdgeS000G003082E0AtanH5 q11EdgeS000G003082E0AtanH4 q11EdgeS000G003082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2bfe1404794ca15e : q11EdgeS000G003082E0AtanH3 = N3.frac (144687927680806980385538383775683173120865136047519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanH3_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 3 3 = q11EdgeS000G003082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH3 = N3.frac (144687927680806980385538383775683173120865136047519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bfe1404794ca15e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH4 = N3.frac (13298113009611757404116135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_789bad4b1656c417
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7889572129279739089 : Int) * (13298113009611757404116135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-104916421772645232344951889835117867455101015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH4) = N3.frac (-104916421772645232344951889835117867455101015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-104916421772645232344951889835117867455101015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687927680806980385538383775683173120865136047519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH4)) = N3.frac (144687927680806980385538383775683173120865136047519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687927680806980385538383775683173120865136047519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687927680806980385538383775683173120865136047519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH4)) = q11EdgeS000G003082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 3 2 q11EdgeS000G003082E0AtanH4 q11EdgeS000G003082E0AtanH3 q11EdgeS000G003082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c6b3e0b8a5d8ee2 : q11EdgeS000G003082E0AtanH2 = N3.frac (1224419308262211971715076382414168660332812137527219289182162858770656653813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanH2_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 2 4 = q11EdgeS000G003082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH2 = N3.frac (1224419308262211971715076382414168660332812137527219289182162858770656653813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c6b3e0b8a5d8ee2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH3 = N3.frac (144687927680806980385538383775683173120865136047519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2bfe1404794ca15e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7889572129279739089 : Int) * (144687927680806980385538383775683173120865136047519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1141525841673737229757120134774227126840601516929759222047745025770191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH3) = N3.frac (-1141525841673737229757120134774227126840601516929759222047745025770191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1141525841673737229757120134774227126840601516929759222047745025770191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224419308262211971715076382414168660332812137527219289182162858770656653813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH3)) = N3.frac (1224419308262211971715076382414168660332812137527219289182162858770656653813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224419308262211971715076382414168660332812137527219289182162858770656653813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224419308262211971715076382414168660332812137527219289182162858770656653813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH3)) = q11EdgeS000G003082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 2 3 q11EdgeS000G003082E0AtanH3 q11EdgeS000G003082E0AtanH2 q11EdgeS000G003082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e3313ca2ba76011 : q11EdgeS000G003082E0AtanH1 = N3.frac (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanH1_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 1 5 = q11EdgeS000G003082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH1 = N3.frac (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e3313ca2ba76011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH2 = N3.frac (1224419308262211971715076382414168660332812137527219289182162858770656653813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c6b3e0b8a5d8ee2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7889572129279739089 : Int) * (1224419308262211971715076382414168660332812137527219289182162858770656653813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9660144449017524937780684305893440032048977666161515586962790331154981732113585530146436996357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH2) = N3.frac (-9660144449017524937780684305893440032048977666161515586962790331154981732113585530146436996357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9660144449017524937780684305893440032048977666161515586962790331154981732113585530146436996357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH2)) = N3.frac (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH2)) = q11EdgeS000G003082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 1 4 q11EdgeS000G003082E0AtanH2 q11EdgeS000G003082E0AtanH1 q11EdgeS000G003082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c1f38e7ce07632e6 : q11EdgeS000G003082E0AtanH0 = N3.frac (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanH0_exact : hsum (-q11EdgeS000G003082E0AtanDown ^ 2) 0 6 = q11EdgeS000G003082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge8 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (-7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E0AtanH0 = N3.frac (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1f38e7ce07632e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E0AtanH1 = N3.frac (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e3313ca2ba76011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7889572129279739089 : Int) * (2467055366344202127641312289941526798926091674344267787773246094244332628294907721690991063974748923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19464011259699233547675086315326079291266626574806150552639839500331927221377538506532324958128138442417004049723751147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH1) = N3.frac (-19464011259699233547675086315326079291266626574806150552639839500331927221377538506532324958128138442417004049723751147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19464011259699233547675086315326079291266626574806150552639839500331927221377538506532324958128138442417004049723751147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH1)) = N3.frac (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082E0AtanDown ^ 2)) * q11EdgeS000G003082E0AtanH1)) = q11EdgeS000G003082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E0AtanDown ^ 2) 0 5 q11EdgeS000G003082E0AtanH1 q11EdgeS000G003082E0AtanH0 q11EdgeS000G003082E0AtanH1_exact hBridge33
theorem q11EdgeS000G003082E0AtanP0_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cdae0ea3bd0f18bb : q11EdgeS000G003082E0AtanP1 = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP1_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP1 = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdae0ea3bd0f18bb
  have hBridge2 : q11EdgeS000G003082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP0 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7889572129279739089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7889572129279739089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP0 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 0 q11EdgeS000G003082E0AtanP0 q11EdgeS000G003082E0AtanP1 q11EdgeS000G003082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e44ba9ab1fab7703 : q11EdgeS000G003082E0AtanP2 = N3.frac (62245348383107636081010754919914549921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP2_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP2 = N3.frac (62245348383107636081010754919914549921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e44ba9ab1fab7703
  have hBridge2 : q11EdgeS000G003082E0AtanP1 = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cdae0ea3bd0f18bb
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7889572129279739089 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62245348383107636081010754919914549921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP1 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (62245348383107636081010754919914549921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62245348383107636081010754919914549921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62245348383107636081010754919914549921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP1 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 1 q11EdgeS000G003082E0AtanP1 q11EdgeS000G003082E0AtanP2 q11EdgeS000G003082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2c70c6229e7c0c17 : q11EdgeS000G003082E0AtanP3 = N3.frac (491089165780673677082995391271652938898799915961745561969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP3_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP3 = N3.frac (491089165780673677082995391271652938898799915961745561969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c70c6229e7c0c17
  have hBridge2 : q11EdgeS000G003082E0AtanP2 = N3.frac (62245348383107636081010754919914549921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e44ba9ab1fab7703
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62245348383107636081010754919914549921 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (491089165780673677082995391271652938898799915961745561969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP2 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (491089165780673677082995391271652938898799915961745561969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (491089165780673677082995391271652938898799915961745561969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (491089165780673677082995391271652938898799915961745561969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP2 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 2 q11EdgeS000G003082E0AtanP2 q11EdgeS000G003082E0AtanP3 q11EdgeS000G003082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cd8da77463b5b0f9 : q11EdgeS000G003082E0AtanP4 = N3.frac (3874483395334440405411202087045760202642442513171052967584480024356001106241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP4_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP4 = N3.frac (3874483395334440405411202087045760202642442513171052967584480024356001106241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd8da77463b5b0f9
  have hBridge2 : q11EdgeS000G003082E0AtanP3 = N3.frac (491089165780673677082995391271652938898799915961745561969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c70c6229e7c0c17
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (491089165780673677082995391271652938898799915961745561969 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3874483395334440405411202087045760202642442513171052967584480024356001106241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP3 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (3874483395334440405411202087045760202642442513171052967584480024356001106241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3874483395334440405411202087045760202642442513171052967584480024356001106241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3874483395334440405411202087045760202642442513171052967584480024356001106241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP3 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 3 q11EdgeS000G003082E0AtanP3 q11EdgeS000G003082E0AtanP4 q11EdgeS000G003082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01f1773acf5724d3 : q11EdgeS000G003082E0AtanP5 = N3.frac (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP5_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP5 = N3.frac (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01f1773acf5724d3
  have hBridge2 : q11EdgeS000G003082E0AtanP4 = N3.frac (3874483395334440405411202087045760202642442513171052967584480024356001106241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cd8da77463b5b0f9
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3874483395334440405411202087045760202642442513171052967584480024356001106241 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP4 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP4 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 4 q11EdgeS000G003082E0AtanP4 q11EdgeS000G003082E0AtanP5 q11EdgeS000G003082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ecf4f04b42931d44 : q11EdgeS000G003082E0AtanP6 = N3.frac (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanP6_exact : (q11EdgeS000G003082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G003082E0AtanP6 = N3.frac (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecf4f04b42931d44
  have hBridge2 : q11EdgeS000G003082E0AtanP5 = N3.frac (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_01f1773acf5724d3
  have hBridge3 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2808838217 : Int) * (2808838217 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7889572129279739089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E0AtanDown ^ 2) = (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanDown) := pow_two q11EdgeS000G003082E0AtanDown
  have hBridge10 : (q11EdgeS000G003082E0AtanDown ^ 2) = N3.frac (7889572129279739089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30568016211187734111700163979677381984610286264798707164006594911439176474244207118231849554449 : Int) * (7889572129279739089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E0AtanP5 * (q11EdgeS000G003082E0AtanDown ^ 2)) = N3.frac (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E0AtanP5 * (q11EdgeS000G003082E0AtanDown ^ 2)) = q11EdgeS000G003082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E0AtanDown ^ 2) 5 q11EdgeS000G003082E0AtanP5 q11EdgeS000G003082E0AtanP6 q11EdgeS000G003082E0AtanP5_exact hBridge19
def q11EdgeS000G003082E0AtanSeries : QI := ⟨((394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Rat) / (45045 * 2 ^ 520)), ((394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082E0AtanShifted : QI := ⟨((394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Rat) / (45045 * 2 ^ 520)), ((394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082E0AtanPositive : QI := ⟨((4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082E0AtanValue : QI := ⟨((1724299994071 : Rat) / 1099511627776), ((1724299994073 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2935c087517110f : q11EdgeS000G003082E0AtanSeries.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_145a84875db80136 : q11EdgeS000G003082E0AtanSeries.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanSeries_exact : atser q11EdgeS000G003082E0AtanRatio = q11EdgeS000G003082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082E0AtanRatio q11EdgeS000G003082E0AtanDown q11EdgeS000G003082E0AtanUp q11EdgeS000G003082E0AtanH0 q11EdgeS000G003082E0AtanP6 q11EdgeS000G003082E0AtanSeries
    q11EdgeS000G003082E0AtanDown_exact q11EdgeS000G003082E0AtanUp_exact q11EdgeS000G003082E0AtanH0_exact q11EdgeS000G003082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0AtanDown = N3.frac (2808838217) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082E0AtanUp = N3.frac (1404419109) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082E0AtanH0 = N3.frac (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c1f38e7ce07632e6
  have hBridge7 : q11EdgeS000G003082E0AtanP6 = N3.frac (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ecf4f04b42931d44
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2808838217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2808838217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2808838217 : Int) * (8947476363559878563924212255904120818473139305526684665807682030573843678361133361853214616790719457786962073881520340796693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (25132013555671173078229404876003278442712673269328191202628490459659974564364607314206999159944782703957537317447991863292615525616381 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) = N3.frac (25132013555671173078229404876003278442712673269328191202628490459659974564364607314206999159944782703957537317447991863292615525616381) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2808838217 : Int) * (241168568747157994041787074887173623430293586791747287336123066295920728440427613725520714467683391237067619156961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) = N3.frac (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat)) = N3.frac (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((25132013555671173078229404876003278442712673269328191202628490459659974564364607314206999159944782703957537317447991863292615525616381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) - ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat))) = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((25132013555671173078229404876003278442712673269328191202628490459659974564364607314206999159944782703957537317447991863292615525616381 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (677403492636209183801629830919734236605375262110666200875782593227206773245951889254356331021973920762838435701273378378537 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394975621122624668863305858756712182772476548631536599359366988922492779498286553674184681063568706612903969408950630858972675226633514615515287944376658728433 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) + ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat))) = N3.frac (394975621122624668863305858756712182772476548631536599359366988922492779498286553674184681063568706612903969408950630858972675226633514615515287944376658728433) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1404419109 : Int) * 1099511627776 - (2808838217 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082E0AtanUp - q11EdgeS000G003082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((394975621122624668863305858756712182772476548631536599359366988922492779498286553674184681063568706612903969408950630858972675226633514615515287944376658728433 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) + ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G003082E0AtanUp - q11EdgeS000G003082E0AtanDown)) = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082E0AtanSeries.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2935c087517110f
  have hBridge52 : q11EdgeS000G003082E0AtanSeries.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_145a84875db80136
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) - ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat))) = q11EdgeS000G003082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanH0) + ((q11EdgeS000G003082E0AtanDown * q11EdgeS000G003082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G003082E0AtanUp - q11EdgeS000G003082E0AtanDown)) = q11EdgeS000G003082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f0f9bc1f679e7077 : q11EdgeS000G003082E0AtanShifted.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e49278313221769c : q11EdgeS000G003082E0AtanShifted.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanShifted_exact : atanS q11EdgeS000G003082E0AtanReduced = q11EdgeS000G003082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082E0AtanReduced q11EdgeS000G003082E0AtanRatio q11EdgeS000G003082E0AtanIndex q11EdgeS000G003082E0AtanSeries q11EdgeS000G003082E0AtanShifted
    q11EdgeS000G003082E0AtanIndex_exact q11EdgeS000G003082E0AtanRatio_exact q11EdgeS000G003082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0AtanSeries.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2935c087517110f
  have hBridge5 : q11EdgeS000G003082E0AtanSeries.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_145a84875db80136
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082E0AtanSeries.lo) = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082E0AtanSeries.hi) = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082E0AtanShifted.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f9bc1f679e7077
  have hBridge17 : q11EdgeS000G003082E0AtanShifted.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e49278313221769c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082E0AtanSeries.lo) = q11EdgeS000G003082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082E0AtanSeries.hi) = q11EdgeS000G003082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bee1541cb5ad6cbe : q11EdgeS000G003082E0AtanPositive.lo = N3.frac (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aee29b6906b498cb : q11EdgeS000G003082E0AtanPositive.hi = N3.frac (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E0AtanPositive_exact : atanP q11EdgeS000G003082E0AtanMagnitude = q11EdgeS000G003082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082E0AtanMagnitude q11EdgeS000G003082E0AtanReduced q11EdgeS000G003082E0AtanShifted q11EdgeS000G003082E0AtanPositive
    q11EdgeS000G003082E0AtanReduced_exact q11EdgeS000G003082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0AtanMagnitude = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (12031994587997138915521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12001257372147138915520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082E0AtanShifted.lo = N3.frac (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0f9bc1f679e7077
  have hBridge24 : q11EdgeS000G003082E0AtanShifted.hi = N3.frac (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e49278313221769c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (394975621263243832312289728819296229988509724873982202695710614412943504744611423649321023421887895025398965249845034971336436554958968679988828755998499706353 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082E0AtanShifted.hi) = N3.frac (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (394975621122624668863305858756707488366272579701892854064638715164233104247720126757412611890197642069965374962358098169598692947362628145155878119864495467023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082E0AtanShifted.lo) = N3.frac (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082E0AtanPositive.lo = N3.frac (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee1541cb5ad6cbe
  have hBridge46 : q11EdgeS000G003082E0AtanPositive.hi = N3.frac (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee29b6906b498cb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082E0AtanShifted.hi) = q11EdgeS000G003082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082E0AtanShifted.lo) = q11EdgeS000G003082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082E0AtanValue_exact : atanI q11EdgeS000G003082E0AtanArgument = q11EdgeS000G003082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082E0AtanArgument q11EdgeS000G003082E0AtanMagnitude q11EdgeS000G003082E0AtanPositive q11EdgeS000G003082E0AtanValue
    q11EdgeS000G003082E0AtanMagnitude_exact q11EdgeS000G003082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0AtanArgument = N3.frac (12031994587997138915521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (12031994587997138915521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031994587997138915521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082E0AtanPositive.lo = N3.frac (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bee1541cb5ad6cbe
  have hBridge10 : q11EdgeS000G003082E0AtanPositive.hi = N3.frac (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee29b6906b498cb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1724299994071 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143222819683225346221422784138084231277964562296509006339799426043210237822729276170534522520008328520481679235175080556697744102374887861457415481651247040112748749737951232 rfl
  have hInt13 : (4624741033579992226717397037325030980944516366923157806795915256410936709326155963462980172705300958627691982836254177632745145068055752717132637392167719592964848173724124307 : Int) * 1099511627776 < ((1724299994071 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2805774778970408864473459813733899844954008256983688062505697767474596699358242030323803503656398726656752134495343787415506082319813262740286255023617591359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082E0AtanPositive.lo) = N3.frac (1724299994071) 1099511627776 := root129_rdn_cert (1724299994071 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1724299994073 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 143222835895511096237383718067735456062571186242649429539404149795851852700370965989042959485230937173067003206490330965028622799239965741989995920887375545878453218101428223 rfl
  have hInt17 : (4624741033582674324423658593884861589849367068234434104218530807062221849953298398788401322784495195290081458426415977785983794903149622473078574558567715297437838071660624749 : Int) * 1099511627776 ≤ (1724299994073 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2805774762758123114457498879804248620169401633037547639306093043721955084480600340505295066691176118004166810524028537007175203622948184859753674584381462854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082E0AtanPositive.hi) = N3.frac (1724299994073) 1099511627776 := root129_rup_cert (1724299994073 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082E0AtanValue.lo = N3.frac (1724299994071) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082E0AtanValue.hi = N3.frac (1724299994073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724299994071 : Int) * 1099511627776 = (1724299994071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082E0AtanPositive.lo) = q11EdgeS000G003082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724299994073 : Int) * 1099511627776 = (1724299994073 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082E0AtanPositive.hi) = q11EdgeS000G003082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082E0 : EV := ⟨⟨((-311855828517 : Rat) / 1099511627776), ((-38981978533 : Rat) / 137438953472)⟩, ⟨((1931022709395 : Rat) / 2199023255552), ((482755677401 : Rat) / 549755813888)⟩, ⟨((1724299994071 : Rat) / 1099511627776), ((1724299994073 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082E0AtU_exact : edge q11EdgeS000G003082E0U q11EdgeS000G003082Y = q11EdgeS000G003082E0 := by
  refine q11Edge082_exact q11EdgeS000G003082E0U q11EdgeS000G003082Y q11EdgeS000G003082E0LogArgument q11EdgeS000G003082E0AtanArgument q11EdgeS000G003082E0LogValue q11EdgeS000G003082E0AtanValue q11EdgeS000G003082E0
    q11EdgeS000G003082E0LogArgument_exact q11EdgeS000G003082E0AtanArgument_exact q11EdgeS000G003082E0LogValue_exact q11EdgeS000G003082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E0U = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (12031994587997138915521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031994587997138915521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082E0LogValue.lo = N3.frac (1931022709395) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082E0LogValue.hi = N3.frac (482755677401) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1931022709395 : Int) * (2199023255552 : Int) = (1931022709395 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) = N3.frac (1931022709395) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482755677401 : Int) * (549755813888 : Int) = (482755677401 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) = N3.frac (482755677401) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082E0AtanValue.lo = N3.frac (1724299994071) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082E0AtanValue.hi = N3.frac (1724299994073) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1931022709395 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268000546157 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268000546157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031994587997138915521 : Int) * (-268000546157 : Int) * (10995195512914132082086683607040000 : Int) = (-3224581120941301426113026684202797 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3224581120941301426113026684202797) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1724299994071 : Int) * (8589996494464165689130221568 : Int) = (82812782981115698789609375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.lo) = N3.frac (82812782981115698789609375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3224581120941301426113026684202797 : Int) * 8589996494464165689130221568 + (82812782981115698789609375 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-3118580758725473331662326684202797 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.lo)) = N3.frac (-3118580758725473331662326684202797) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482755677401 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67000136487 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67000136487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031994587997138915521 : Int) * (-67000136487 : Int) * (2748798878228533020521670901760000 : Int) = (-806145279606653639305406162714727 : Int) * 5000036031976438645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) - (1 : Rat))) = N3.frac (-806145279606653639305406162714727) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1724299994073 : Int) * (8589996494464165689130221568 : Int) = (82812782981211752589140625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.hi) = N3.frac (82812782981211752589140625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-806145279606653639305406162714727 : Int) * 8589996494464165689130221568 + (82812782981211752589140625 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (-779645189052665878476881162714727 : Int) * 2748798878228533020521670901760000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.hi)) = N3.frac (-779645189052665878476881162714727) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-311855828517 : Int) * 10995195512914132082086683607040000 ≤ (-3118580758725473331662326684202797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9079135524990237963003219597590528 rfl
  have hInt80 : (-3118580758725473331662326684202797 : Int) * 1099511627776 < ((-311855828517 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916059987923894119083464009449471 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.lo))) = N3.frac (-311855828517) 1099511627776 := root129_rdn_cert (-311855828517 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-311855828264 : Int)-1) * 2748798878228533020521670901760000 < (-779645189052665878476881162714727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 838125634319310649933243348942847 rfl
  have hInt84 : (-779645189052665878476881162714727 : Int) * 1099511627776 ≤ (-311855828264 : Int) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910673243909222370588427552817152 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.hi))) = N3.frac (-311855828264) 1099511627776 := root129_rup_cert (-311855828264 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082E0.g.lo = N3.frac (-311855828517) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-311855828517 : Int) * 1099511627776 = (-311855828517 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.lo))) = q11EdgeS000G003082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082E0.g.hi = N3.frac (-38981978533) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-311855828264 : Int) * 137438953472 = (-38981978533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E0AtanValue.hi))) = q11EdgeS000G003082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082E0.l.lo = N3.frac (1931022709395) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1931022709395 : Int) * 2199023255552 = (1931022709395 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.lo) = q11EdgeS000G003082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082E0.l.hi = N3.frac (482755677401) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482755677401 : Int) * 549755813888 = (482755677401 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E0LogValue.hi) = q11EdgeS000G003082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082E0.a.lo = N3.frac (1724299994071) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724299994071 : Int) * 1099511627776 = (1724299994071 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082E0AtanValue.lo = q11EdgeS000G003082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082E0.a.hi = N3.frac (1724299994073) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724299994073 : Int) * 1099511627776 = (1724299994073 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082E0AtanValue.hi = q11EdgeS000G003082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082E0_exact : edge (q11EdgeS000G003082X) q11EdgeS000G003082Y = q11EdgeS000G003082E0 := by
  rw [q11EdgeS000G003082E0U_exact]
  exact q11EdgeS000G003082E0AtU_exact

end Li2Lean.P0.Q11Data
end
