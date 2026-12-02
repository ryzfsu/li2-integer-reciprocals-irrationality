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
def q11EdgeS000G003082E2U : Rat := ((2031922524044261625521 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082E2LogArgument : Rat := ((4129653920156612454914405361501761238521441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082E2AtanArgument : Rat := ((2031922524044261625521 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082E2U_exact : q11EdgeS000G003082X - 2 = q11EdgeS000G003082E2U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 1 - (2 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (2031922524044261625521 : Int) * 5000036031976438645000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082X - (2 : Rat)) = N3.frac (2031922524044261625521) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082E2U = N3.frac (2031922524044261625521) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2031922524044261625521 : Int) * 5000036031976438645000 = (2031922524044261625521 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - (2 : Rat)) = q11EdgeS000G003082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082E2LogArgument_exact : q11EdgeS000G003082E2U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082E2LogArgument := by
  have hBridge1 : q11EdgeS000G003082E2U = N3.frac (2031922524044261625521) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2031922524044261625521 : Int) * (2031922524044261625521 : Int) * (25000360321062689776075068417449436025000000 : Int) = (4128709143718402963691905361501761238521441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082E2U * q11EdgeS000G003082E2U) = N3.frac (4128709143718402963691905361501761238521441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2U ^ 2) = (q11EdgeS000G003082E2U * q11EdgeS000G003082E2U) := pow_two q11EdgeS000G003082E2U
  have hBridge8 : (q11EdgeS000G003082E2U ^ 2) = N3.frac (4128709143718402963691905361501761238521441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4128709143718402963691905361501761238521441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082E2U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082E2LogArgument = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 = (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082E2U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082E2AtanArgument_exact : q11EdgeS000G003082E2U / q11EdgeS000G003082Y = q11EdgeS000G003082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G003082E2U = N3.frac (2031922524044261625521) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2031922524044261625521 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (2031922524044261625521 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082E2U / q11EdgeS000G003082Y) = N3.frac (2031922524044261625521) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082E2AtanArgument = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2031922524044261625521 : Int) * 30737215850000000000 = (2031922524044261625521 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082E2U / q11EdgeS000G003082Y) = q11EdgeS000G003082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082E2LogK : Int := -3
def q11EdgeS000G003082E2LogDown : Rat := ((726485929897 : Rat) / 549755813888)
def q11EdgeS000G003082E2LogUp : Rat := ((1452971859795 : Rat) / 1099511627776)
def q11EdgeS000G003082E2LogY : Rat := ((176730116009 : Rat) / 1276241743785)
theorem q11EdgeS000G003082E2LogK_exact : logRed q11EdgeS000G003082E2LogArgument = q11EdgeS000G003082E2LogK := by
  have hBridge1 : q11EdgeS000G003082E2LogArgument = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1802695615006732785479454974641322045271839 : Int) * 4129653920156612454914405361501761238521441 + (297776068734886372864605093734341762169171 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082E2LogArgument.num = (4129653920156612454914405361501761238521441 : Int) ∧ q11EdgeS000G003082E2LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-1802695615006732785479454974641322045271839) (297776068734886372864605093734341762169171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4129653920156612454914405361501761238521441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4129653920156612454914405361501761238521441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4129653920156612454914405361501761238521441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125045040132836222009383552181179503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4129653920156612454914405361501761238521441 : Int) * 8 * (3125045040132836222009383552181179503125000 : Int) = (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G003082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4129653920156612454914405361501761238521441) (3125045040132836222009383552181179503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3125045040132836222009383552181179503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125045040132836222009383552181179503124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4129653920156612454914405361501761238521441 : Int) * 3 ≤ (4 : Int) * 3125045040132836222009383552181179503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111218400061507523294318124219434296935677 rfl
  have hBridge43 : (q11EdgeS000G003082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3125045040132836222009383552181179503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125045040132836222009383552181179503124999 rfl
  have hInt46 : (2 : Int) * 3125045040132836222009383552181179503125000 ≤ (4129653920156612454914405361501761238521441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6138871680204164920724448980142924709314323 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G003082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4129653920156612454914405361501761238521441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G003082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G003082E2LogDown_exact : rdn (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK) = q11EdgeS000G003082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G003082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G003082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G003082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G003082E2LogArgument = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := rfl
  have hInt11 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3125045040132836222009383552181179503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4129653920156612454914405361501761238521441 : Int) * 8 * (3125045040132836222009383552181179503125000 : Int) = (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK) = N3.frac (4129653920156612454914405361501761238521441) (3125045040132836222009383552181179503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3125045040132836222009383552181179503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1452971859794 : Int) * 3125045040132836222009383552181179503125000 ≤ (4129653920156612454914405361501761238521441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1114082851950554243740795357527304530895216 rfl
  have hInt19 : (4129653920156612454914405361501761238521441 : Int) * 1099511627776 < ((1452971859794 : Int)+1) * 3125045040132836222009383552181179503125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2010962188182281978268588194653874972229783 rfl
  have hBridge20 : (rdn (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK)) = N3.frac (1452971859794) 1099511627776 := root129_rdn_cert (1452971859794 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G003082E2LogDown = N3.frac (726485929897) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1452971859794 : Int) * 549755813888 = (726485929897 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK)) = q11EdgeS000G003082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G003082E2LogUp_exact : rup (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK) = q11EdgeS000G003082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G003082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G003082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G003082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G003082E2LogArgument = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := rfl
  have hInt18 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125045040132836222009383552181179503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4129653920156612454914405361501761238521441 : Int) * 8 * (3125045040132836222009383552181179503125000 : Int) = (4129653920156612454914405361501761238521441 : Int) * 25000360321062689776075068417449436025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK) = N3.frac (4129653920156612454914405361501761238521441) (3125045040132836222009383552181179503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3125045040132836222009383552181179503125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1452971859795 : Int)-1) * 3125045040132836222009383552181179503125000 < (4129653920156612454914405361501761238521441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114082851950554243740795357527304530895215 rfl
  have hInt26 : (4129653920156612454914405361501761238521441 : Int) * 1099511627776 ≤ (1452971859795 : Int) * 3125045040132836222009383552181179503125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2010962188182281978268588194653874972229784 rfl
  have hBridge27 : (rup (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK)) = N3.frac (1452971859795) 1099511627776 := root129_rup_cert (1452971859795 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G003082E2LogUp = N3.frac (1452971859795) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1452971859795 : Int) * 1099511627776 = (1452971859795 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G003082E2LogArgument / pow2z q11EdgeS000G003082E2LogK)) = q11EdgeS000G003082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G003082E2LogY_exact : logCoordinate q11EdgeS000G003082E2LogDown = q11EdgeS000G003082E2LogY := by
  have hBridge1 : q11EdgeS000G003082E2LogDown = N3.frac (726485929897) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((726485929897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (176730116009 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082E2LogDown - (1 : Rat)) = N3.frac (176730116009) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((726485929897 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1276241743785 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082E2LogDown + (1 : Rat)) = N3.frac (1276241743785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (176730116009 : Int) * 549755813888 * (1276241743785 : Int) = (176730116009 : Int) * 549755813888 * (1276241743785 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082E2LogDown - (1 : Rat)) / (q11EdgeS000G003082E2LogDown + (1 : Rat))) = N3.frac (176730116009) (1276241743785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082E2LogDown = ((q11EdgeS000G003082E2LogDown - (1 : Rat)) / (q11EdgeS000G003082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082E2LogDown = N3.frac (176730116009) (1276241743785) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt23 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176730116009 : Int) * 1276241743785 = (176730116009 : Int) * 1276241743785 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082E2LogDown = q11EdgeS000G003082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082E2LogH0 : Rat := ((296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244 : Rat) / 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375)
def q11EdgeS000G003082E2LogH1 : Rat := ((60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949 : Rat) / 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375)
def q11EdgeS000G003082E2LogH2 : Rat := ((22490246206624095581656314774722138271092464991529784113247294424441369504 : Rat) / 110909090508565148444834214553891080389896054836358235741029160353406109375)
def q11EdgeS000G003082E2LogH3 : Rat := ((9874902591989108226527391458211020666211256322909 : Rat) / 68092809390897071388536161903568649201775240599375)
def q11EdgeS000G003082E2LogH4 : Rat := ((673993506648672030747452 : Rat) / 5972240958124384482462825)
def q11EdgeS000G003082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082E2LogP1 : Rat := ((31233533904554598088081 : Rat) / 1628792988579377586126225)
def q11EdgeS000G003082E2LogP2 : Rat := ((975533640166961597590650562635751100634262561 : Rat) / 2652966599645340443709201113126051267601632750625)
def q11EdgeS000G003082E2LogP3 : Rat := ((30469363025188360370708884189147131702284310099460521586771958635441 : Rat) / 4321133396437603186162371995606145989216729409208762431468668585197640625)
def q11EdgeS000G003082E2LogP4 : Rat := ((951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721 : Rat) / 7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625)
def q11EdgeS000G003082E2LogP5 : Rat := ((29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401 : Rat) / 11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625)
def q11EdgeS000G003082E2LogP6 : Rat := ((928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481 : Rat) / 18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625)
theorem q11EdgeS000G003082E2LogH6_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 6 0 = q11EdgeS000G003082E2LogH6 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082E2LogH5_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 5 1 = q11EdgeS000G003082E2LogH5 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1628792988579377586126225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH6)) = q11EdgeS000G003082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 5 0 q11EdgeS000G003082E2LogH6 q11EdgeS000G003082E2LogH5 q11EdgeS000G003082E2LogH6_exact hBridge32
theorem q11EdgeS000G003082E2LogH4_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 4 2 = q11EdgeS000G003082E2LogH4 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH4 = N3.frac (673993506648672030747452) (5972240958124384482462825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17916722874373153447388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (1 : Int) * (17916722874373153447388475 : Int) = (31233533904554598088081 : Int) * 1628792988579377586126225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH5) = N3.frac (31233533904554598088081) (17916722874373153447388475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17916722874373153447388475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5972240958124384482462825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17916722874373153447388475 + (31233533904554598088081 : Int) * 9) * (5972240958124384482462825 : Int) = (673993506648672030747452 : Int) * 9 * 17916722874373153447388475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH5)) = N3.frac (673993506648672030747452) (5972240958124384482462825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5972240958124384482462825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5972240958124384482462825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (673993506648672030747452 : Int) * 5972240958124384482462825 = (673993506648672030747452 : Int) * 5972240958124384482462825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH5)) = q11EdgeS000G003082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 4 1 q11EdgeS000G003082E2LogH5 q11EdgeS000G003082E2LogH4 q11EdgeS000G003082E2LogH5_exact hBridge32
theorem q11EdgeS000G003082E2LogH3_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 3 3 = q11EdgeS000G003082E2LogH3 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH3 = N3.frac (9874902591989108226527391458211020666211256322909) (68092809390897071388536161903568649201775240599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH4 = N3.frac (673993506648672030747452) (5972240958124384482462825) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5972240958124384482462825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9727544198699581626933737414795521314539320085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (673993506648672030747452 : Int) * (9727544198699581626933737414795521314539320085625 : Int) = (21051199041360942799093434773642764524562319612 : Int) * 1628792988579377586126225 * 5972240958124384482462825 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH4) = N3.frac (21051199041360942799093434773642764524562319612) (9727544198699581626933737414795521314539320085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9727544198699581626933737414795521314539320085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68092809390897071388536161903568649201775240599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9727544198699581626933737414795521314539320085625 + (21051199041360942799093434773642764524562319612 : Int) * 7) * (68092809390897071388536161903568649201775240599375 : Int) = (9874902591989108226527391458211020666211256322909 : Int) * 7 * 9727544198699581626933737414795521314539320085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH4)) = N3.frac (9874902591989108226527391458211020666211256322909) (68092809390897071388536161903568649201775240599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68092809390897071388536161903568649201775240599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68092809390897071388536161903568649201775240599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9874902591989108226527391458211020666211256322909 : Int) * 68092809390897071388536161903568649201775240599375 = (9874902591989108226527391458211020666211256322909 : Int) * 68092809390897071388536161903568649201775240599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH4)) = q11EdgeS000G003082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 3 2 q11EdgeS000G003082E2LogH4 q11EdgeS000G003082E2LogH3 q11EdgeS000G003082E2LogH4_exact hBridge32
theorem q11EdgeS000G003082E2LogH2_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 2 4 = q11EdgeS000G003082E2LogH2 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH2 = N3.frac (22490246206624095581656314774722138271092464991529784113247294424441369504) (110909090508565148444834214553891080389896054836358235741029160353406109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH3 = N3.frac (9874902591989108226527391458211020666211256322909) (68092809390897071388536161903568649201775240599375) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68092809390897071388536161903568649201775240599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (9874902591989108226527391458211020666211256322909 : Int) * (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) = (308428104911065892689471863943922193113254024258136965041462353760147629 : Int) * 1628792988579377586126225 * 68092809390897071388536161903568649201775240599375 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH3) = N3.frac (308428104911065892689471863943922193113254024258136965041462353760147629) (110909090508565148444834214553891080389896054836358235741029160353406109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110909090508565148444834214553891080389896054836358235741029160353406109375 + (308428104911065892689471863943922193113254024258136965041462353760147629 : Int) * 5) * (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) = (22490246206624095581656314774722138271092464991529784113247294424441369504 : Int) * 5 * 110909090508565148444834214553891080389896054836358235741029160353406109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH3)) = N3.frac (22490246206624095581656314774722138271092464991529784113247294424441369504) (110909090508565148444834214553891080389896054836358235741029160353406109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22490246206624095581656314774722138271092464991529784113247294424441369504 : Int) * 110909090508565148444834214553891080389896054836358235741029160353406109375 = (22490246206624095581656314774722138271092464991529784113247294424441369504 : Int) * 110909090508565148444834214553891080389896054836358235741029160353406109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH3)) = q11EdgeS000G003082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 2 3 q11EdgeS000G003082E2LogH3 q11EdgeS000G003082E2LogH2 q11EdgeS000G003082E2LogH3_exact hBridge32
theorem q11EdgeS000G003082E2LogH1_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 1 5 = q11EdgeS000G003082E2LogH1 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH1 = N3.frac (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949) (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH2 = N3.frac (22490246206624095581656314774722138271092464991529784113247294424441369504) (110909090508565148444834214553891080389896054836358235741029160353406109375) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110909090508565148444834214553891080389896054836358235741029160353406109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (22490246206624095581656314774722138271092464991529784113247294424441369504 : Int) * (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) = (702449867416374126279663794279032419658843658545050584882377790070633318135516938459399659281824 : Int) * 1628792988579377586126225 * 110909090508565148444834214553891080389896054836358235741029160353406109375 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH2) = N3.frac (702449867416374126279663794279032419658843658545050584882377790070633318135516938459399659281824) (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 + (702449867416374126279663794279032419658843658545050584882377790070633318135516938459399659281824 : Int) * 3) * (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) = (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949 : Int) * 3 * 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH2)) = N3.frac (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949) (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949 : Int) * 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 = (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949 : Int) * 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH2)) = q11EdgeS000G003082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 1 4 q11EdgeS000G003082E2LogH2 q11EdgeS000G003082E2LogH1 q11EdgeS000G003082E2LogH2_exact hBridge32
theorem q11EdgeS000G003082E2LogH0_exact : hsum (q11EdgeS000G003082E2LogY ^ 2) 0 6 = q11EdgeS000G003082E2LogH0 := by
  have hBridge1 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt2 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge6 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge8 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082E2LogH0 = N3.frac (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244) (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082E2LogH1 = N3.frac (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949) (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375) := rfl
  have hInt19 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31233533904554598088081 : Int) * (60918432864105210415090517616615258124890736979084583416637967611314362402780785869442117961234949 : Int) * (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) = (1902697938273363160518107101796501347828213770846421578872905474730090807591585127265022281988754397204607068389037542869 : Int) * 1628792988579377586126225 * 180647948990066508866432561467008677115695679961618598495266769463731187253935806792948154905859375 := rfl
  have hBridge23 : ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH1) = N3.frac (1902697938273363160518107101796501347828213770846421578872905474730090807591585127265022281988754397204607068389037542869) (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 + (1902697938273363160518107101796501347828213770846421578872905474730090807591585127265022281988754397204607068389037542869 : Int) * 1) * (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) = (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244 : Int) * 1 * 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH1)) = N3.frac (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244) (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244 : Int) * 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 = (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244 : Int) * 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082E2LogY ^ 2) * q11EdgeS000G003082E2LogH1)) = q11EdgeS000G003082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 0 5 q11EdgeS000G003082E2LogH1 q11EdgeS000G003082E2LogH0 q11EdgeS000G003082E2LogH1_exact hBridge32
theorem q11EdgeS000G003082E2LogP0_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082E2LogP0 := by
  have hBridge1 : q11EdgeS000G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082E2LogP1_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082E2LogP1 := by
  have hBridge1 : q11EdgeS000G003082E2LogP1 = N3.frac (31233533904554598088081) (1628792988579377586126225) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31233533904554598088081 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP0 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31233533904554598088081 : Int) * 1628792988579377586126225 = (31233533904554598088081 : Int) * 1628792988579377586126225 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP0 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 0 q11EdgeS000G003082E2LogP0 q11EdgeS000G003082E2LogP1 q11EdgeS000G003082E2LogP0_exact hBridge19
theorem q11EdgeS000G003082E2LogP2_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082E2LogP2 := by
  have hBridge1 : q11EdgeS000G003082E2LogP2 = N3.frac (975533640166961597590650562635751100634262561) (2652966599645340443709201113126051267601632750625) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP1 = N3.frac (31233533904554598088081) (1628792988579377586126225) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2652966599645340443709201113126051267601632750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31233533904554598088081 : Int) * (31233533904554598088081 : Int) * (2652966599645340443709201113126051267601632750625 : Int) = (975533640166961597590650562635751100634262561 : Int) * 1628792988579377586126225 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP1 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (975533640166961597590650562635751100634262561) (2652966599645340443709201113126051267601632750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2652966599645340443709201113126051267601632750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2652966599645340443709201113126051267601632750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (975533640166961597590650562635751100634262561 : Int) * 2652966599645340443709201113126051267601632750625 = (975533640166961597590650562635751100634262561 : Int) * 2652966599645340443709201113126051267601632750625 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP1 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 1 q11EdgeS000G003082E2LogP1 q11EdgeS000G003082E2LogP2 q11EdgeS000G003082E2LogP1_exact hBridge19
theorem q11EdgeS000G003082E2LogP3_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082E2LogP3 := by
  have hBridge1 : q11EdgeS000G003082E2LogP3 = N3.frac (30469363025188360370708884189147131702284310099460521586771958635441) (4321133396437603186162371995606145989216729409208762431468668585197640625) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP2 = N3.frac (975533640166961597590650562635751100634262561) (2652966599645340443709201113126051267601632750625) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (2652966599645340443709201113126051267601632750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4321133396437603186162371995606145989216729409208762431468668585197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (975533640166961597590650562635751100634262561 : Int) * (31233533904554598088081 : Int) * (4321133396437603186162371995606145989216729409208762431468668585197640625 : Int) = (30469363025188360370708884189147131702284310099460521586771958635441 : Int) * 2652966599645340443709201113126051267601632750625 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP2 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (30469363025188360370708884189147131702284310099460521586771958635441) (4321133396437603186162371995606145989216729409208762431468668585197640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4321133396437603186162371995606145989216729409208762431468668585197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4321133396437603186162371995606145989216729409208762431468668585197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30469363025188360370708884189147131702284310099460521586771958635441 : Int) * 4321133396437603186162371995606145989216729409208762431468668585197640625 = (30469363025188360370708884189147131702284310099460521586771958635441 : Int) * 4321133396437603186162371995606145989216729409208762431468668585197640625 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP2 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 2 q11EdgeS000G003082E2LogP2 q11EdgeS000G003082E2LogP3 q11EdgeS000G003082E2LogP2_exact hBridge19
theorem q11EdgeS000G003082E2LogP4_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082E2LogP4 := by
  have hBridge1 : q11EdgeS000G003082E2LogP4 = N3.frac (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721) (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP3 = N3.frac (30469363025188360370708884189147131702284310099460521586771958635441) (4321133396437603186162371995606145989216729409208762431468668585197640625) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (4321133396437603186162371995606145989216729409208762431468668585197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30469363025188360370708884189147131702284310099460521586771958635441 : Int) * (31233533904554598088081 : Int) * (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 : Int) = (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721 : Int) * 4321133396437603186162371995606145989216729409208762431468668585197640625 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP3 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721) (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721 : Int) * 7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 = (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721 : Int) * 7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP3 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 3 q11EdgeS000G003082E2LogP3 q11EdgeS000G003082E2LogP4 q11EdgeS000G003082E2LogP3_exact hBridge19
theorem q11EdgeS000G003082E2LogP5_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082E2LogP5 := by
  have hBridge1 : q11EdgeS000G003082E2LogP5 = N3.frac (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401) (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP4 = N3.frac (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721) (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (951665883097402910103521321742226862433592082950841794371410772178094806091423196286278721 : Int) * (31233533904554598088081 : Int) * (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 : Int) = (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401 : Int) * 7038231778833760085705164732480857549962169349153971369945458550534981321581914550374603437890625 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP4 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401) (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401 : Int) * 11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 = (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401 : Int) * 11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP4 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 4 q11EdgeS000G003082E2LogP4 q11EdgeS000G003082E2LogP5 q11EdgeS000G003082E2LogP4_exact hBridge19
theorem q11EdgeS000G003082E2LogP6_exact : (q11EdgeS000G003082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082E2LogP6 := by
  have hBridge1 : q11EdgeS000G003082E2LogP6 = N3.frac (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481) (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625) := rfl
  have hBridge2 : q11EdgeS000G003082E2LogP5 = N3.frac (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401) (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625) := rfl
  have hBridge3 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hInt4 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge8 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge10 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge9.trans hBridge8
  have hInt11 : (11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29723888625530626406324333460662673499102999345180127121873249937003235813639431372306993059499880942200874024401 : Int) * (31233533904554598088081 : Int) * (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 : Int) = (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481 : Int) * 11463822573360988983888441971692019438860470558034864612799910730285093988146977479459824223687933810610905563478994140625 * 1628792988579377586126225 := rfl
  have hBridge15 : (q11EdgeS000G003082E2LogP5 * (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481) (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481 : Int) * 18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 = (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481 : Int) * 18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 := rfl
  have hBridge19 : (q11EdgeS000G003082E2LogP5 * (q11EdgeS000G003082E2LogY ^ 2)) = q11EdgeS000G003082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2LogY ^ 2) 5 q11EdgeS000G003082E2LogP5 q11EdgeS000G003082E2LogP6 q11EdgeS000G003082E2LogP5_exact hBridge19
def q11EdgeS000G003082E2LogPositive : QI := ⟨((-494971720897 : Rat) / 274877906944), ((-1979886883555 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082E2LogPositive_exact : logPos q11EdgeS000G003082E2LogArgument q11EdgeS000G003082E2LogK = q11EdgeS000G003082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082E2LogArgument q11EdgeS000G003082E2LogK q11EdgeS000G003082E2LogDown q11EdgeS000G003082E2LogUp q11EdgeS000G003082E2LogY q11EdgeS000G003082E2LogH0 q11EdgeS000G003082E2LogP6 q11EdgeS000G003082E2LogPositive
    q11EdgeS000G003082E2LogDown_exact q11EdgeS000G003082E2LogUp_exact q11EdgeS000G003082E2LogY_exact q11EdgeS000G003082E2LogH0_exact q11EdgeS000G003082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2LogDown = N3.frac (726485929897) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082E2LogUp = N3.frac (1452971859795) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082E2LogY = N3.frac (176730116009) (1276241743785) := rfl
  have hBridge7 : q11EdgeS000G003082E2LogH0 = N3.frac (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244) (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375) := rfl
  have hBridge8 : q11EdgeS000G003082E2LogP6 = N3.frac (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481) (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (726485929897 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726485929896 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1276241743785 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1276241743784 rfl
  have hInt15 : (0 : Int) * 1276241743785 ≤ (176730116009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176730116009 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176730116009 : Int) * (296140810654538747080321451041891666945246958093741279974070614218714169836697340433400510689979055536217849864349887152244 : Int) * (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) = (52336999821975935993890720083644728218043885555061257906649648162831240134051649560216638592599843118696034307623100469782140764674196 : Int) * 1276241743785 * 294238112716265383919803343940095165597418744322894858395197708743984079029105755306135488407990301139013242795960849609375 := rfl
  have hBridge21 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0) = N3.frac (52336999821975935993890720083644728218043885555061257906649648162831240134051649560216638592599843118696034307623100469782140764674196) (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (52336999821975935993890720083644728218043885555061257906649648162831240134051649560216638592599843118696034307623100469782140764674196 : Int) * (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) = (104673999643951871987781440167289456436087771110122515813299296325662480268103299120433277185199686237392068615246200939564281529348392 : Int) * 1 * 375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) = N3.frac (104673999643951871987781440167289456436087771110122515813299296325662480268103299120433277185199686237392068615246200939564281529348392) (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23830233213646159681557357352880409173250758831014495133859521944277497041197727394289893822595579521964924224908884071427949743908835330230180260201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176730116009 : Int) * (928382083160715591654340617532867030225586056581657769153387585362403867633294053675186529481575689133179233864153290393683930741264481 : Int) * (23830233213646159681557357352880409173250758831014495133859521944277497041197727394289893822595579521964924224908884071427949743908835330230180260201416015625 : Int) = (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 1276241743785 * 18672193829808376300035957966117224994926950301136513717266305303903108094493495610504020137155099865980618399279311637429876879153593066650390625 := rfl
  have hBridge31 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) = N3.frac (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329) (23830233213646159681557357352880409173250758831014495133859521944277497041197727394289893822595579521964924224908884071427949743908835330230180260201416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1276241743785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (176730116009 : Int) * (176730116009 : Int) * (1628792988579377586126225 : Int) = (31233533904554598088081 : Int) * 1276241743785 * 1276241743785 := rfl
  have hBridge36 : (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) = N3.frac (31233533904554598088081) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082E2LogY ^ 2) = (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogY) := pow_two q11EdgeS000G003082E2LogY
  have hBridge38 : (q11EdgeS000G003082E2LogY ^ 2) = N3.frac (31233533904554598088081) (1628792988579377586126225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1628792988579377586126225 - (31233533904554598088081 : Int) * 1) * (1628792988579377586126225 : Int) = (1597559454674822988038144 : Int) * 1 * 1628792988579377586126225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2)) = N3.frac (1597559454674822988038144) (1628792988579377586126225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (23830233213646159681557357352880409173250758831014495133859521944277497041197727394289893822595579521964924224908884071427949743908835330230180260201416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1628792988579377586126225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23373267594165542929236971457474904295227281036536221252626330186932516558292462286381886029495191706475929043532696439464886081024866436493239910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1597559454674822988038144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 1628792988579377586126225 * (23373267594165542929236971457474904295227281036536221252626330186932516558292462286381886029495191706475929043532696439464886081024866436493239910400000000000 : Int) = (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 23830233213646159681557357352880409173250758831014495133859521944277497041197727394289893822595579521964924224908884071427949743908835330230180260201416015625 * (1597559454674822988038144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))) = N3.frac (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329) (23373267594165542929236971457474904295227281036536221252626330186932516558292462286381886029495191706475929043532696439464886081024866436493239910400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23373267594165542929236971457474904295227281036536221252626330186932516558292462286381886029495191706475929043532696439464886081024866436493239910400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * (11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 : Int) = (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 1 * 23373267594165542929236971457474904295227281036536221252626330186932516558292462286381886029495191706475929043532696439464886081024866436493239910400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2)))) = N3.frac (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329) (11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G003082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G003082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G003082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G003082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1452971859795 : Int) * 549755813888 - (726485929897 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452971859794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (726485929897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1452971859794 : Int) = (1 : Int) * 1099511627776 * (726485929897 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) / q11EdgeS000G003082E2LogDown) = N3.frac (1) (1452971859794) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((104673999643951871987781440167289456436087771110122515813299296325662480268103299120433277185199686237392068615246200939564281529348392 : Int) * 11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 - (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375) * (18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000 : Int) = (5119069523920467871351617068958060625593655043377515137375953933310486237856220179755743027322335988996884804711603099063449009668501264728304576278961041211 : Int) * 375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 * 11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) = N3.frac (5119069523920467871351617068958060625593655043377515137375953933310486237856220179755743027322335988996884804711603099063449009668501264728304576278961041211) (18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5119069523920467871351617068958060625593655043377515137375953933310486237856220179755743027322335988996884804711603099063449009668501264728304576278961041211 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000) * (179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000 : Int) = (-322942108165659778711627178629725740623006997201542599371203139363519006635892863233519844733647154982017070902239053731394063003676129787445716619500183077117565341 : Int) * 18364710252558640872971906145158853374821435100135602412777830861161263010086934653585767594603364912231087105632832916722410492233823628673259929600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogK : Rat) * L2.hi)) = N3.frac (-322942108165659778711627178629725740623006997201542599371203139363519006635892863233519844733647154982017070902239053731394063003676129787445716619500183077117565341) (179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((104673999643951871987781440167289456436087771110122515813299296325662480268103299120433277185199686237392068615246200939564281529348392 : Int) * 11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 + (164073073257670351904526689564984289622139133219689215524014329676438025833942338376825588159992970168620886651801552357834826360782793090481176329 : Int) * 375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375) * (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) = (7166697334210576542226013444921202309917047935065933378492968054940343783575035565327386527109302972499607795338176239956755443910375006607070696388662633543 : Int) * 375518962061013916506642318264381166720898039549496403177497770477258783148383178921081872235286195453021532680124663660058886083984375 * 11686633797082771464618485728737452147613640518268110626313165093466258279146231143190943014747595853237964521766348219732443040512433218246619955200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) = N3.frac (7166697334210576542226013444921202309917047935065933378492968054940343783575035565327386527109302972499607795338176239956755443910375006607070696388662633543) (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452971859794 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7166697334210576542226013444921202309917047935065933378492968054940343783575035565327386527109302972499607795338176239956755443910375006607070696388662633543 : Int) * 1452971859794 + (1 : Int) * 25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000) * (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) = (7166697334228271719307575990599796906382951191854902491796179227053718687243838207086666746560649951676081446099366545462528397433095400596537054148662633543 : Int) * 25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 * 1452971859794 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) / q11EdgeS000G003082E2LogDown)) = N3.frac (7166697334228271719307575990599796906382951191854902491796179227053718687243838207086666746560649951676081446099366545462528397433095400596537054148662633543) (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7166697334228271719307575990599796906382951191854902491796179227053718687243838207086666746560649951676081446099366545462528397433095400596537054148662633543 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000) * (1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000 : Int) = (-2260594757123504354326485764220616399096482762786967703232987710513402212253066602935151422268745676054514860407447968922245240354792892485403963044240576701540355253 : Int) * 25710594353582097222160668603222394724750009140189843377888963205625768214121708515020074632444710877123521947885966083411374689127353080142563901440000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) / q11EdgeS000G003082E2LogDown)) + ((q11EdgeS000G003082E2LogK : Rat) * L2.lo)) = N3.frac (-2260594757123504354326485764220616399096482762786967703232987710513402212253066602935151422268745676054514860407447968922245240354792892485403963044240576701540355253) (1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1979886883588 : Int) * 179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000 ≤ (-322942108165659778711627178629725740623006997201542599371203139363519006635892863233519844733647154982017070902239053731394063003676129787445716619500183077117565341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70557208700706516392896167879388682239279370538307002284970482284592006038906542452733154189833786966960061504464073556404571535991897685204433348457193795049488384 rfl
  have hInt114 : (-322942108165659778711627178629725740623006997201542599371203139363519006635892863233519844733647154982017070902239053731394063003676129787445716619500183077117565341 : Int) * 1099511627776 < ((-1979886883588 : Int)+1) * 179342873560142977275116270948816927488490577149761742312283504503527959082880221226423511666048485471006710015945633952367289963220933873762304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108785664859436460882220103069428245249211206611454740027313022218935953043973678773690357476214698504046648511481560395962718427229036188557870651542806204950511615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogK : Rat) * L2.hi))) = N3.frac (-1979886883588) 1099511627776 := root129_rdn_cert (-1979886883588 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1979886883555 : Int)-1) * 1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000 < (-2260594757123504354326485764220616399096482762786967703232987710513402212253066602935151422268745676054514860407447968922245240354792892485403963044240576701540355253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28965982126746846907443303914453772370389821243688119658098353248922773937407598338323978235319731471955002217592118517551410580549755197606377140383069220657692671 rfl
  have hInt118 : (-2260594757123504354326485764220616399096482762786967703232987710513402212253066602935151422268745676054514860407447968922245240354792892485403963044240576701540355253 : Int) * 1099511627776 ≤ (-1979886883555 : Int) * 1255400114921000840925813896641718492419434040048332196185984531524695713580161548584964581662339398297046970111619437666571029742546537116336128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1226434132794253994018370592727264720049044218804644076527886178275772939642753950246640603427019666825091967894027319149019619161996781918729750859616930779342307328 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) / q11EdgeS000G003082E2LogDown)) + ((q11EdgeS000G003082E2LogK : Rat) * L2.lo))) = N3.frac (-1979886883555) 1099511627776 := root129_rup_cert (-1979886883555 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082E2LogPositive.lo = N3.frac (-494971720897) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G003082E2LogPositive.hi = N3.frac (-1979886883555) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1979886883588 : Int) * 274877906944 = (-494971720897 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogK : Rat) * L2.hi))) = q11EdgeS000G003082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1979886883555 : Int) * 1099511627776 = (-1979886883555 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082E2LogY * q11EdgeS000G003082E2LogP6) / ((1 : Rat) - (q11EdgeS000G003082E2LogY ^ 2))))) + ((q11EdgeS000G003082E2LogUp - q11EdgeS000G003082E2LogDown) / q11EdgeS000G003082E2LogDown)) + ((q11EdgeS000G003082E2LogK : Rat) * L2.lo))) = q11EdgeS000G003082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082E2LogValue : QI := ⟨((-494971720897 : Rat) / 274877906944), ((-1979886883555 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082E2LogValue_exact : logI q11EdgeS000G003082E2LogArgument = q11EdgeS000G003082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082E2LogArgument q11EdgeS000G003082E2LogK q11EdgeS000G003082E2LogPositive q11EdgeS000G003082E2LogValue q11EdgeS000G003082E2LogK_exact q11EdgeS000G003082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2LogArgument = N3.frac (4129653920156612454914405361501761238521441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (4129653920156612454914405361501761238521441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4129653920156612454914405361501761238521440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082E2LogPositive.lo = N3.frac (-494971720897) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G003082E2LogPositive.hi = N3.frac (-1979886883555) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082E2LogValue.lo = N3.frac (-494971720897) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G003082E2LogValue.hi = N3.frac (-1979886883555) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-494971720897 : Int) * 274877906944 = (-494971720897 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G003082E2LogPositive.lo = q11EdgeS000G003082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1979886883555 : Int) * 1099511627776 = (-1979886883555 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082E2LogPositive.hi = q11EdgeS000G003082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082E2AtanMagnitude : Rat := ((2031922524044261625521 : Rat) / 30737215850000000000)
def q11EdgeS000G003082E2AtanReduced : Rat := ((30737215850000000000 : Rat) / 2031922524044261625521)
def q11EdgeS000G003082E2AtanRatio : Rat := ((30737215850000000000 : Rat) / 2031922524044261625521)
def q11EdgeS000G003082E2AtanDown : Rat := ((16632487623 : Rat) / 1099511627776)
def q11EdgeS000G003082E2AtanUp : Rat := ((2079060953 : Rat) / 137438953472)
def q11EdgeS000G003082E2AtanIndex : Nat := 0
theorem q11EdgeS000G003082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082E2AtanArgument = q11EdgeS000G003082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082E2AtanArgument = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (2031922524044261625521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031922524044261625521 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082E2AtanMagnitude = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031922524044261625521 : Int) * 30737215850000000000 = (2031922524044261625521 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082E2AtanArgument = q11EdgeS000G003082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082E2AtanMagnitude = q11EdgeS000G003082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G003082E2AtanMagnitude = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (2031922524044261625521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001185308194261625520 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (2031922524044261625521 : Int) = (30737215850000000000 : Int) * 1 * (2031922524044261625521 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082E2AtanMagnitude) = N3.frac (30737215850000000000) (2031922524044261625521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082E2AtanReduced = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hInt14 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 2031922524044261625521 = (30737215850000000000 : Int) * 2031922524044261625521 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082E2AtanMagnitude) = q11EdgeS000G003082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082E2AtanIndex_exact : atIdx q11EdgeS000G003082E2AtanReduced = q11EdgeS000G003082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G003082E2AtanReduced = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2031922524044261625521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2031922524044261625520 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 2031922524044261625521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1786024797244261625520 rfl
  have hBridge13 : q11EdgeS000G003082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082E2AtanIndex]
theorem q11EdgeS000G003082E2AtanRatio_exact : (q11EdgeS000G003082E2AtanReduced - (q11EdgeS000G003082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082E2AtanReduced * ((q11EdgeS000G003082E2AtanIndex : Rat) / 4)) = q11EdgeS000G003082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G003082E2AtanReduced = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 2031922524044261625521) * (2031922524044261625521 : Int) = (30737215850000000000 : Int) * 2031922524044261625521 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082E2AtanReduced - ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (2031922524044261625521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2031922524044261625521 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082E2AtanReduced * ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082E2AtanReduced * ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (2031922524044261625521 : Int) = (30737215850000000000 : Int) * 2031922524044261625521 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082E2AtanReduced - ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082E2AtanReduced * ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (2031922524044261625521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082E2AtanRatio = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hInt35 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2031922524044261625521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 2031922524044261625521 = (30737215850000000000 : Int) * 2031922524044261625521 := rfl
  have hBridge38 : ((q11EdgeS000G003082E2AtanReduced - ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082E2AtanReduced * ((q11EdgeS000G003082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082E2AtanDown_exact : rdn q11EdgeS000G003082E2AtanRatio = q11EdgeS000G003082E2AtanDown := by
  have hBridge1 : q11EdgeS000G003082E2AtanRatio = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hInt2 : 0 < (2031922524044261625521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16632487623 : Int) * 2031922524044261625521 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474666058948106573417 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((16632487623 : Int)+1) * 2031922524044261625521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1557256465096155052103 rfl
  have hBridge5 : (rdn q11EdgeS000G003082E2AtanRatio) = N3.frac (16632487623) 1099511627776 := root129_rdn_cert (16632487623 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16632487623 : Int) * 1099511627776 = (16632487623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082E2AtanRatio) = q11EdgeS000G003082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082E2AtanUp_exact : rup q11EdgeS000G003082E2AtanRatio = q11EdgeS000G003082E2AtanUp := by
  have hBridge1 : q11EdgeS000G003082E2AtanRatio = N3.frac (30737215850000000000) (2031922524044261625521) := rfl
  have hInt2 : 0 < (2031922524044261625521 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16632487624 : Int)-1) * 2031922524044261625521 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474666058948106573416 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (16632487624 : Int) * 2031922524044261625521 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1557256465096155052104 rfl
  have hBridge5 : (rup q11EdgeS000G003082E2AtanRatio) = N3.frac (16632487624) 1099511627776 := root129_rup_cert (16632487624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082E2AtanUp = N3.frac (2079060953) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16632487624 : Int) * 137438953472 = (2079060953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082E2AtanRatio) = q11EdgeS000G003082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082E2AtanH0 : Rat := ((994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G003082E2AtanH1 : Rat := ((822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G003082E2AtanH2 : Rat := ((136024990933790923772134252304344688284768937930878835155234407973701802157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G003082E2AtanH3 : Rat := ((16073657253647156752719144535423558977115899526311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G003082E2AtanH4 : Rat := ((13295694258960157688056775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082E2AtanP1 : Rat := ((276639644529248190129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082E2AtanP2 : Rat := ((76529492925268798089965394906822133036641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082E2AtanP3 : Rat := ((21171091718849974530104528059292005425253373700365508091516689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082E2AtanP4 : Rat := ((5856763287398767018673592658446119973456152582702273850486028968231428551848562881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082E2AtanP5 : Rat := ((1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082E2AtanP6 : Rat := ((448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082E2AtanH6_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 6 0 = q11EdgeS000G003082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082E2AtanH5_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 5 1 = q11EdgeS000G003082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-276639644529248190129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH6)) = q11EdgeS000G003082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 5 0 q11EdgeS000G003082E2AtanH6 q11EdgeS000G003082E2AtanH5 q11EdgeS000G003082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_78063951f50e0d10 : q11EdgeS000G003082E2AtanH4 = N3.frac (13295694258960157688056775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanH4_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 4 2 = q11EdgeS000G003082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH4 = N3.frac (13295694258960157688056775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78063951f50e0d10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-276639644529248190129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-276639644529248190129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH5) = N3.frac (-276639644529248190129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-276639644529248190129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295694258960157688056775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH5)) = N3.frac (13295694258960157688056775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295694258960157688056775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295694258960157688056775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH5)) = q11EdgeS000G003082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 4 1 q11EdgeS000G003082E2AtanH5 q11EdgeS000G003082E2AtanH4 q11EdgeS000G003082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8c655a05f84b812 : q11EdgeS000G003082E2AtanH3 = N3.frac (16073657253647156752719144535423558977115899526311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanH3_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 3 3 = q11EdgeS000G003082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH3 = N3.frac (16073657253647156752719144535423558977115899526311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8c655a05f84b812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH4 = N3.frac (13295694258960157688056775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78063951f50e0d10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-276639644529248190129 : Int) * (13295694258960157688056775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-408679570396478217341232065079177014194063775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH4) = N3.frac (-408679570396478217341232065079177014194063775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-408679570396478217341232065079177014194063775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073657253647156752719144535423558977115899526311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH4)) = N3.frac (16073657253647156752719144535423558977115899526311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073657253647156752719144535423558977115899526311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073657253647156752719144535423558977115899526311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH4)) = q11EdgeS000G003082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 3 2 q11EdgeS000G003082E2AtanH4 q11EdgeS000G003082E2AtanH3 q11EdgeS000G003082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_067ed748fc254159 : q11EdgeS000G003082E2AtanH2 = N3.frac (136024990933790923772134252304344688284768937930878835155234407973701802157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanH2_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 2 4 = q11EdgeS000G003082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH2 = N3.frac (136024990933790923772134252304344688284768937930878835155234407973701802157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_067ed748fc254159
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH3 = N3.frac (16073657253647156752719144535423558977115899526311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8c655a05f84b812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-276639644529248190129 : Int) * (16073657253647156752719144535423558977115899526311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-4446610828933921155931050572007486789464425708764924025853905165984119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH3) = N3.frac (-4446610828933921155931050572007486789464425708764924025853905165984119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-4446610828933921155931050572007486789464425708764924025853905165984119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136024990933790923772134252304344688284768937930878835155234407973701802157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH3)) = N3.frac (136024990933790923772134252304344688284768937930878835155234407973701802157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136024990933790923772134252304344688284768937930878835155234407973701802157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136024990933790923772134252304344688284768937930878835155234407973701802157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH3)) = q11EdgeS000G003082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 2 3 q11EdgeS000G003082E2AtanH3 q11EdgeS000G003082E2AtanH2 q11EdgeS000G003082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64cee8f292f5231c : q11EdgeS000G003082E2AtanH1 = N3.frac (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanH1_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 1 5 = q11EdgeS000G003082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH1 = N3.frac (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64cee8f292f5231c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH2 = N3.frac (136024990933790923772134252304344688284768937930878835155234407973701802157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_067ed748fc254159
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-276639644529248190129 : Int) * (136024990933790923772134252304344688284768937930878835155234407973701802157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-37629905139018128986776836752969148856072523569545047321353892966695177091699397127937878308253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH2) = N3.frac (-37629905139018128986776836752969148856072523569545047321353892966695177091699397127937878308253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-37629905139018128986776836752969148856072523569545047321353892966695177091699397127937878308253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH2)) = N3.frac (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH2)) = q11EdgeS000G003082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 1 4 q11EdgeS000G003082E2AtanH2 q11EdgeS000G003082E2AtanH1 q11EdgeS000G003082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78aaa39b5f7ccde0 : q11EdgeS000G003082E2AtanH0 = N3.frac (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanH0_exact : hsum (-q11EdgeS000G003082E2AtanDown ^ 2) 0 6 = q11EdgeS000G003082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge8 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (-276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082E2AtanH0 = N3.frac (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78aaa39b5f7ccde0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082E2AtanH1 = N3.frac (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_64cee8f292f5231c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-276639644529248190129 : Int) * (822242119114133327335123026365018656675473023536602681287646957332654508894271513567456589835657001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-75821589182903197477170867662111986531100118175194102844190167910348166776309063125395630856362679862347803109625981043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH1) = N3.frac (-75821589182903197477170867662111986531100118175194102844190167910348166776309063125395630856362679862347803109625981043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-75821589182903197477170867662111986531100118175194102844190167910348166776309063125395630856362679862347803109625981043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH1)) = N3.frac (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082E2AtanDown ^ 2)) * q11EdgeS000G003082E2AtanH1)) = q11EdgeS000G003082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082E2AtanDown ^ 2) 0 5 q11EdgeS000G003082E2AtanH1 q11EdgeS000G003082E2AtanH0 q11EdgeS000G003082E2AtanH1_exact hBridge33
theorem q11EdgeS000G003082E2AtanP0_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9d34bb10c6400faf : q11EdgeS000G003082E2AtanP1 = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP1_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP1 = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d34bb10c6400faf
  have hBridge2 : q11EdgeS000G003082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP0 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276639644529248190129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (276639644529248190129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP0 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 0 q11EdgeS000G003082E2AtanP0 q11EdgeS000G003082E2AtanP1 q11EdgeS000G003082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36807cf6fdb8f37e : q11EdgeS000G003082E2AtanP2 = N3.frac (76529492925268798089965394906822133036641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP2_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP2 = N3.frac (76529492925268798089965394906822133036641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36807cf6fdb8f37e
  have hBridge2 : q11EdgeS000G003082E2AtanP1 = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9d34bb10c6400faf
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276639644529248190129 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (76529492925268798089965394906822133036641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP1 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (76529492925268798089965394906822133036641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76529492925268798089965394906822133036641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (76529492925268798089965394906822133036641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP1 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 1 q11EdgeS000G003082E2AtanP1 q11EdgeS000G003082E2AtanP2 q11EdgeS000G003082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1146b581f176e873 : q11EdgeS000G003082E2AtanP3 = N3.frac (21171091718849974530104528059292005425253373700365508091516689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP3_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP3 = N3.frac (21171091718849974530104528059292005425253373700365508091516689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1146b581f176e873
  have hBridge2 : q11EdgeS000G003082E2AtanP2 = N3.frac (76529492925268798089965394906822133036641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36807cf6fdb8f37e
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76529492925268798089965394906822133036641 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21171091718849974530104528059292005425253373700365508091516689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP2 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (21171091718849974530104528059292005425253373700365508091516689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21171091718849974530104528059292005425253373700365508091516689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21171091718849974530104528059292005425253373700365508091516689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP2 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 2 q11EdgeS000G003082E2AtanP2 q11EdgeS000G003082E2AtanP3 q11EdgeS000G003082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_624e06984951976d : q11EdgeS000G003082E2AtanP4 = N3.frac (5856763287398767018673592658446119973456152582702273850486028968231428551848562881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP4_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP4 = N3.frac (5856763287398767018673592658446119973456152582702273850486028968231428551848562881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_624e06984951976d
  have hBridge2 : q11EdgeS000G003082E2AtanP3 = N3.frac (21171091718849974530104528059292005425253373700365508091516689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1146b581f176e873
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21171091718849974530104528059292005425253373700365508091516689 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5856763287398767018673592658446119973456152582702273850486028968231428551848562881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP3 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (5856763287398767018673592658446119973456152582702273850486028968231428551848562881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5856763287398767018673592658446119973456152582702273850486028968231428551848562881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5856763287398767018673592658446119973456152582702273850486028968231428551848562881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP3 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 3 q11EdgeS000G003082E2AtanP3 q11EdgeS000G003082E2AtanP4 q11EdgeS000G003082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ff40a8a971b75b49 : q11EdgeS000G003082E2AtanP5 = N3.frac (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP5_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP5 = N3.frac (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff40a8a971b75b49
  have hBridge2 : q11EdgeS000G003082E2AtanP4 = N3.frac (5856763287398767018673592658446119973456152582702273850486028968231428551848562881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_624e06984951976d
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5856763287398767018673592658446119973456152582702273850486028968231428551848562881 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP4 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP4 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 4 q11EdgeS000G003082E2AtanP4 q11EdgeS000G003082E2AtanP5 q11EdgeS000G003082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c73a4c5a3a90248 : q11EdgeS000G003082E2AtanP6 = N3.frac (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanP6_exact : (q11EdgeS000G003082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G003082E2AtanP6 = N3.frac (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c73a4c5a3a90248
  have hBridge2 : q11EdgeS000G003082E2AtanP5 = N3.frac (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff40a8a971b75b49
  have hBridge3 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16632487623 : Int) * (16632487623 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (276639644529248190129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082E2AtanDown ^ 2) = (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanDown) := pow_two q11EdgeS000G003082E2AtanDown
  have hBridge10 : (q11EdgeS000G003082E2AtanDown ^ 2) = N3.frac (276639644529248190129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1620212913917945963954573742172684283326990161502503871323811708167884482631570776393481706058900001649 : Int) * (276639644529248190129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082E2AtanP5 * (q11EdgeS000G003082E2AtanDown ^ 2)) = N3.frac (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082E2AtanP5 * (q11EdgeS000G003082E2AtanDown ^ 2)) = q11EdgeS000G003082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082E2AtanDown ^ 2) 5 q11EdgeS000G003082E2AtanP5 q11EdgeS000G003082E2AtanP6 q11EdgeS000G003082E2AtanP5_exact hBridge19
def q11EdgeS000G003082E2AtanSeries : QI := ⟨((259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Rat) / (5005 * 2 ^ 520)), ((259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G003082E2AtanShifted : QI := ⟨((259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Rat) / (5005 * 2 ^ 520)), ((259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G003082E2AtanPositive : QI := ⟨((509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Rat) / (95462799072265625 * 2 ^ 520)), ((509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G003082E2AtanValue : QI := ⟨((106904850441 : Rat) / 68719476736), ((855238803529 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_362a7603c67637a4 : q11EdgeS000G003082E2AtanSeries.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e133bb2006013d7c : q11EdgeS000G003082E2AtanSeries.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanSeries_exact : atser q11EdgeS000G003082E2AtanRatio = q11EdgeS000G003082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082E2AtanRatio q11EdgeS000G003082E2AtanDown q11EdgeS000G003082E2AtanUp q11EdgeS000G003082E2AtanH0 q11EdgeS000G003082E2AtanP6 q11EdgeS000G003082E2AtanSeries
    q11EdgeS000G003082E2AtanDown_exact q11EdgeS000G003082E2AtanUp_exact q11EdgeS000G003082E2AtanH0_exact q11EdgeS000G003082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2AtanDown = N3.frac (16632487623) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082E2AtanUp = N3.frac (2079060953) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G003082E2AtanH0 = N3.frac (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78aaa39b5f7ccde0
  have hBridge7 : q11EdgeS000G003082E2AtanP6 = N3.frac (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2c73a4c5a3a90248
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (16632487623 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16632487623 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16632487623 : Int) * (994090381474276903820051710353497459630405630121075858336959662100238986309707550869288065381996702422960373406398158968717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (16534195966014259095661771491674527452064663797458310205233582943332487125138277284583076638287674920076702521701375728057171946689691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) = N3.frac (16534195966014259095661771491674527452064663797458310205233582943332487125138277284583076638287674920076702521701375728057171946689691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16632487623 : Int) * (448215124567957968994336288042577591280533531002088169743830664870538705357754711657798751607264290372322772301328365522721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) = N3.frac (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat)) = N3.frac (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16534195966014259095661771491674527452064663797458310205233582943332487125138277284583076638287674920076702521701375728057171946689691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) - ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat))) = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16534195966014259095661771491674527452064663797458310205233582943332487125138277284583076638287674920076702521701375728057171946689691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7454932511817964141682516067967934683990626675228718270418986614067095914205299028718271547532674666507536572062891266015476957782183 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259852013328474886330997124606242958418478115543509898868001578685475805665531385408366185418931789692532848141966470665756246308501257635135150472148798151463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) + ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat))) = N3.frac (259852013328474886330997124606242958418478115543509898868001578685475805665531385408366185418931789692532848141966470665756246308501257635135150472148798151463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2079060953 : Int) * 1099511627776 - (16632487623 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082E2AtanUp - q11EdgeS000G003082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((259852013328474886330997124606242958418478115543509898868001578685475805665531385408366185418931789692532848141966470665756246308501257635135150472148798151463 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) + ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G003082E2AtanUp - q11EdgeS000G003082E2AtanDown)) = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082E2AtanSeries.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_362a7603c67637a4
  have hBridge52 : q11EdgeS000G003082E2AtanSeries.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e133bb2006013d7c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) - ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat))) = q11EdgeS000G003082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanH0) + ((q11EdgeS000G003082E2AtanDown * q11EdgeS000G003082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G003082E2AtanUp - q11EdgeS000G003082E2AtanDown)) = q11EdgeS000G003082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8f2951f30511ecf4 : q11EdgeS000G003082E2AtanShifted.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b5a2a09fd9e3904 : q11EdgeS000G003082E2AtanShifted.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanShifted_exact : atanS q11EdgeS000G003082E2AtanReduced = q11EdgeS000G003082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082E2AtanReduced q11EdgeS000G003082E2AtanRatio q11EdgeS000G003082E2AtanIndex q11EdgeS000G003082E2AtanSeries q11EdgeS000G003082E2AtanShifted
    q11EdgeS000G003082E2AtanIndex_exact q11EdgeS000G003082E2AtanRatio_exact q11EdgeS000G003082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2AtanSeries.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_362a7603c67637a4
  have hBridge5 : q11EdgeS000G003082E2AtanSeries.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e133bb2006013d7c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082E2AtanSeries.lo) = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082E2AtanSeries.hi) = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082E2AtanShifted.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f2951f30511ecf4
  have hBridge17 : q11EdgeS000G003082E2AtanShifted.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b5a2a09fd9e3904
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082E2AtanSeries.lo) = q11EdgeS000G003082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082E2AtanSeries.hi) = q11EdgeS000G003082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2d29f2ecc65ae6a4 : q11EdgeS000G003082E2AtanPositive.lo = N3.frac (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d21d933e00d934c : q11EdgeS000G003082E2AtanPositive.hi = N3.frac (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082E2AtanPositive_exact : atanP q11EdgeS000G003082E2AtanMagnitude = q11EdgeS000G003082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082E2AtanMagnitude q11EdgeS000G003082E2AtanReduced q11EdgeS000G003082E2AtanShifted q11EdgeS000G003082E2AtanPositive
    q11EdgeS000G003082E2AtanReduced_exact q11EdgeS000G003082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2AtanMagnitude = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (2031922524044261625521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001185308194261625520 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082E2AtanShifted.lo = N3.frac (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f2951f30511ecf4
  have hBridge24 : q11EdgeS000G003082E2AtanShifted.hi = N3.frac (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b5a2a09fd9e3904
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (259852013344099237825328665724307852553592912903781632572039759295525886248456370961159112347633921738365625457621404456018886456092974753409988340106780482343 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082E2AtanShifted.hi) = N3.frac (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (259852013328474886330991384308208858586089020006137563558294905902935879552463162788673353755077851612280735072874870506263035505340769208860318554891305870553 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082E2AtanShifted.lo) = N3.frac (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082E2AtanPositive.lo = N3.frac (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d29f2ecc65ae6a4
  have hBridge46 : q11EdgeS000G003082E2AtanPositive.hi = N3.frac (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d21d933e00d934c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082E2AtanShifted.hi) = q11EdgeS000G003082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082E2AtanShifted.lo) = q11EdgeS000G003082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082E2AtanValue_exact : atanI q11EdgeS000G003082E2AtanArgument = q11EdgeS000G003082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082E2AtanArgument q11EdgeS000G003082E2AtanMagnitude q11EdgeS000G003082E2AtanPositive q11EdgeS000G003082E2AtanValue
    q11EdgeS000G003082E2AtanMagnitude_exact q11EdgeS000G003082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2AtanArgument = N3.frac (2031922524044261625521) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (2031922524044261625521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031922524044261625521 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082E2AtanPositive.lo = N3.frac (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d29f2ecc65ae6a4
  have hBridge10 : q11EdgeS000G003082E2AtanPositive.hi = N3.frac (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d21d933e00d934c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1710477607056 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211060519779782823269924426777753702037720685418896693762316207626339146492617031033195360878680343599046290345704817615996864290316289930675134648680871928901416527748661248 rfl
  have hInt13 : (509740893475267722125594663678926064916716751960925639535032981397991030109040302408444688354121029110123625365059440237975300937640303810872613171474711974167085079469781173 : Int) * 1099511627776 < ((1710477607056 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 116605880070620977918395861874688973099165183390014091664961258320083846527490891910619975363142662531757466735463945492025783089926837913963050963015665671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G003082E2AtanPositive.lo) = N3.frac (1710477607056) 1099511627776 := root129_rdn_cert (1710477607056 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1710477607058 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211060521581268289380048343772037885359102499104543102322895338798614169799737411429205243683193028585760064125348210456354876939040042708698896763109564607319828135344603135 rfl
  have hInt17 : (509740893475565732981846057228625528723369105755903781351073567155926232052076218397472567452532956170790060947955157554963469101837045101551384355634218373655435614461857611 : Int) * 1099511627776 ≤ (1710477607058 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 116605878269135511808271944880404789777783369704367683104382127147808823220370511514610092558629977545043692955820552651667770441203085135939288848586972992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G003082E2AtanPositive.hi) = N3.frac (1710477607058) 1099511627776 := root129_rup_cert (1710477607058 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082E2AtanValue.lo = N3.frac (106904850441) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G003082E2AtanValue.hi = N3.frac (855238803529) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710477607056 : Int) * 68719476736 = (106904850441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082E2AtanPositive.lo) = q11EdgeS000G003082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710477607058 : Int) * 549755813888 = (855238803529 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082E2AtanPositive.hi) = q11EdgeS000G003082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082E2 : EV := ⟨⟨((-419300528297 : Rat) / 549755813888), ((-838601056587 : Rat) / 1099511627776)⟩, ⟨((-494971720897 : Rat) / 549755813888), ((-1979886883555 : Rat) / 2199023255552)⟩, ⟨((106904850441 : Rat) / 68719476736), ((855238803529 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G003082E2AtU_exact : edge q11EdgeS000G003082E2U q11EdgeS000G003082Y = q11EdgeS000G003082E2 := by
  refine q11Edge082_exact q11EdgeS000G003082E2U q11EdgeS000G003082Y q11EdgeS000G003082E2LogArgument q11EdgeS000G003082E2AtanArgument q11EdgeS000G003082E2LogValue q11EdgeS000G003082E2AtanValue q11EdgeS000G003082E2
    q11EdgeS000G003082E2LogArgument_exact q11EdgeS000G003082E2AtanArgument_exact q11EdgeS000G003082E2LogValue_exact q11EdgeS000G003082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082E2U = N3.frac (2031922524044261625521) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (2031922524044261625521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031922524044261625521 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082E2LogValue.lo = N3.frac (-494971720897) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G003082E2LogValue.hi = N3.frac (-1979886883555) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-494971720897 : Int) * (549755813888 : Int) = (-494971720897 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) = N3.frac (-494971720897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1979886883555 : Int) * (2199023255552 : Int) = (-1979886883555 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) = N3.frac (-1979886883555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082E2AtanValue.lo = N3.frac (106904850441) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G003082E2AtanValue.hi = N3.frac (855238803529) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-494971720897 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1044727534785 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1044727534785) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (549759775645706604104334180352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2031922524044261625521 : Int) * (-1044727534785 : Int) * (549759775645706604104334180352000 : Int) = (-424561081883775267251226234249597 : Int) * 5000036031976438645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) - (1 : Rat))) = N3.frac (-424561081883775267251226234249597) (549759775645706604104334180352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536874780904010355570638848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (106904850441 : Int) * (536874780904010355570638848 : Int) = (5134308536589038577890625 : Int) * 1000007206395287729 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.lo) = N3.frac (5134308536589038577890625) (536874780904010355570638848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (549759775645706604104334180352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536874780904010355570638848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549759775645706604104334180352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-424561081883775267251226234249597 : Int) * 536874780904010355570638848 + (5134308536589038577890625 : Int) * 549759775645706604104334180352000) * (549759775645706604104334180352000 : Int) = (-419303549942308091747466234249597 : Int) * 549759775645706604104334180352000 * 536874780904010355570638848 := rfl
  have hBridge57 : ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.lo)) = N3.frac (-419303549942308091747466234249597) (549759775645706604104334180352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1979886883555 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4178910139107 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4178910139107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2031922524044261625521 : Int) * (-4178910139107 : Int) * (10995195512914132082086683607040000 : Int) = (-8491221637608451901731064051349747 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8491221637608451901731064051349747) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (855238803529 : Int) * (4294998247232082844565110784 : Int) = (41074468292760335522890625 : Int) * 1000007206395287729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.hi) = N3.frac (41074468292760335522890625) (4294998247232082844565110784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8491221637608451901731064051349747 : Int) * 4294998247232082844565110784 + (41074468292760335522890625 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-8386070998778985442792464051349747 : Int) * 10995195512914132082086683607040000 * 4294998247232082844565110784 := rfl
  have hBridge77 : ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.hi)) = N3.frac (-8386070998778985442792464051349747) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549759775645706604104334180352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-838601056594 : Int) * 549759775645706604104334180352000 ≤ (-419303549942308091747466234249597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47465953865349114684835499081728 rfl
  have hInt80 : (-419303549942308091747466234249597 : Int) * 1099511627776 < ((-838601056594 : Int)+1) * 549759775645706604104334180352000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 502293821780357489419498681270271 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.lo))) = N3.frac (-838601056594) 1099511627776 := root129_rdn_cert (-838601056594 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-838601056587 : Int)-1) * 10995195512914132082086683607040000 < (-8386070998778985442792464051349747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8839370288330944623079021323747327 rfl
  have hInt84 : (-8386070998778985442792464051349747 : Int) * 1099511627776 ≤ (-838601056587 : Int) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2155825224583187459007662283292672 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.hi))) = N3.frac (-838601056587) 1099511627776 := root129_rup_cert (-838601056587 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082E2.g.lo = N3.frac (-419300528297) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-838601056594 : Int) * 549755813888 = (-419300528297 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.lo))) = q11EdgeS000G003082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082E2.g.hi = N3.frac (-838601056587) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-838601056587 : Int) * 1099511627776 = (-838601056587 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082E2AtanValue.hi))) = q11EdgeS000G003082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082E2.l.lo = N3.frac (-494971720897) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-494971720897 : Int) * 549755813888 = (-494971720897 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.lo) = q11EdgeS000G003082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082E2.l.hi = N3.frac (-1979886883555) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1979886883555 : Int) * 2199023255552 = (-1979886883555 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082E2LogValue.hi) = q11EdgeS000G003082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082E2.a.lo = N3.frac (106904850441) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (106904850441 : Int) * 68719476736 = (106904850441 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G003082E2AtanValue.lo = q11EdgeS000G003082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082E2.a.hi = N3.frac (855238803529) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855238803529 : Int) * 549755813888 = (855238803529 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G003082E2AtanValue.hi = q11EdgeS000G003082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082E2_exact : edge (q11EdgeS000G003082X - 2) q11EdgeS000G003082Y = q11EdgeS000G003082E2 := by
  rw [q11EdgeS000G003082E2U_exact]
  exact q11EdgeS000G003082E2AtU_exact

end Li2Lean.P0.Q11Data
end
