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
def q11EdgeS000G003082P02U : Rat := ((9531976572008919593021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082P02LogArgument : Rat := ((90859522145765123378638472967163660271906441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082P02AtanArgument : Rat := ((9531976572008919593021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082P02U_exact : q11EdgeS000G003082X - pinnedEdge 2 = q11EdgeS000G003082P02U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (16 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (9531976572008919593021 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 2) = N3.frac (9531976572008919593021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P02U = N3.frac (9531976572008919593021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9531976572008919593021 : Int) * 5000036031976438645000 = (9531976572008919593021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 2) = q11EdgeS000G003082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P02LogArgument_exact : q11EdgeS000G003082P02U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P02LogArgument := by
  have hBridge1 : q11EdgeS000G003082P02U = N3.frac (9531976572008919593021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9531976572008919593021 : Int) * (9531976572008919593021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (90858577369326913887415972967163660271906441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082P02U * q11EdgeS000G003082P02U) = N3.frac (90858577369326913887415972967163660271906441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02U ^ 2) = (q11EdgeS000G003082P02U * q11EdgeS000G003082P02U) := pow_two q11EdgeS000G003082P02U
  have hBridge8 : (q11EdgeS000G003082P02U ^ 2) = N3.frac (90858577369326913887415972967163660271906441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90858577369326913887415972967163660271906441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P02U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P02LogArgument = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 = (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P02U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P02AtanArgument_exact : q11EdgeS000G003082P02U / q11EdgeS000G003082Y = q11EdgeS000G003082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P02U = N3.frac (9531976572008919593021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9531976572008919593021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (9531976572008919593021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P02U / q11EdgeS000G003082Y) = N3.frac (9531976572008919593021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P02AtanArgument = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9531976572008919593021 : Int) * 30737215850000000000 = (9531976572008919593021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P02U / q11EdgeS000G003082Y) = q11EdgeS000G003082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P02LogK : Int := 2
def q11EdgeS000G003082P02LogDown : Rat := ((998996612553 : Rat) / 1099511627776)
def q11EdgeS000G003082P02LogUp : Rat := ((499498306277 : Rat) / 549755813888)
def q11EdgeS000G003082P02LogY : Rat := ((-100515015223 : Rat) / 2098508240329)
theorem q11EdgeS000G003082P02LogK_exact : logRed q11EdgeS000G003082P02LogArgument = q11EdgeS000G003082P02LogK := by
  have hBridge1 : q11EdgeS000G003082P02LogArgument = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2426599053873222893901743069927649522143161 : Int) * 90859522145765123378638472967163660271906441 + (-8819058111275848536579094585113895823798944 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P02LogArgument.num = (90859522145765123378638472967163660271906441 : Int) ∧ q11EdgeS000G003082P02LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (2426599053873222893901743069927649522143161) (-8819058111275848536579094585113895823798944) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90859522145765123378638472967163660271906441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90859522145765123378638472967163660271906441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90859522145765123378638472967163660271906441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90859522145765123378638472967163660271906441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P02LogArgument / pow2z (2 : Int)) = N3.frac (90859522145765123378638472967163660271906441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100001441284250759104300273669797744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100001441284250759104300273669797744099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (90859522145765123378638472967163660271906441 : Int) * 3 ≤ (4 : Int) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127427198699707666281285675777699995584280677 rfl
  have hBridge42 : (q11EdgeS000G003082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100001441284250759104300273669797744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100001441284250759104300273669797744099999999 rfl
  have hInt45 : (2 : Int) * 100001441284250759104300273669797744100000000 ≤ (90859522145765123378638472967163660271906441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72575683868793851927314871561895492615719323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90859522145765123378638472967163660271906441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G003082P02LogDown_exact : rdn (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK) = q11EdgeS000G003082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogArgument = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90859522145765123378638472967163660271906441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK) = N3.frac (90859522145765123378638472967163660271906441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998996612553 : Int) * 100001441284250759104300273669797744100000000 ≤ (90859522145765123378638472967163660271906441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55496817201462387266284282816972019388905216 rfl
  have hInt18 : (90859522145765123378638472967163660271906441 : Int) * 1099511627776 < ((998996612553 : Int)+1) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44504624082788371838015990852825724711094783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK)) = N3.frac (998996612553) 1099511627776 := root129_rdn_cert (998996612553 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P02LogDown = N3.frac (998996612553) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998996612553 : Int) * 1099511627776 = (998996612553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK)) = q11EdgeS000G003082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P02LogUp_exact : rup (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK) = q11EdgeS000G003082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogArgument = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90859522145765123378638472967163660271906441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (90859522145765123378638472967163660271906441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK) = N3.frac (90859522145765123378638472967163660271906441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998996612554 : Int)-1) * 100001441284250759104300273669797744100000000 < (90859522145765123378638472967163660271906441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55496817201462387266284282816972019388905215 rfl
  have hInt18 : (90859522145765123378638472967163660271906441 : Int) * 1099511627776 ≤ (998996612554 : Int) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44504624082788371838015990852825724711094784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK)) = N3.frac (998996612554) 1099511627776 := root129_rup_cert (998996612554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P02LogUp = N3.frac (499498306277) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998996612554 : Int) * 549755813888 = (499498306277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P02LogArgument / pow2z q11EdgeS000G003082P02LogK)) = q11EdgeS000G003082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P02LogY_exact : logCoordinate q11EdgeS000G003082P02LogDown = q11EdgeS000G003082P02LogY := by
  have hBridge1 : q11EdgeS000G003082P02LogDown = N3.frac (998996612553) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998996612553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100515015223 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P02LogDown - (1 : Rat)) = N3.frac (-100515015223) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998996612553 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098508240329 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P02LogDown + (1 : Rat)) = N3.frac (2098508240329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100515015223 : Int) * 1099511627776 * (2098508240329 : Int) = (-100515015223 : Int) * 1099511627776 * (2098508240329 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P02LogDown - (1 : Rat)) / (q11EdgeS000G003082P02LogDown + (1 : Rat))) = N3.frac (-100515015223) (2098508240329) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P02LogDown = ((q11EdgeS000G003082P02LogDown - (1 : Rat)) / (q11EdgeS000G003082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P02LogDown = N3.frac (-100515015223) (2098508240329) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt23 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100515015223 : Int) * 2098508240329 = (-100515015223 : Int) * 2098508240329 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P02LogDown = q11EdgeS000G003082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P02LogH0 : Rat := ((820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644 : Rat) / 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495)
def q11EdgeS000G003082P02LogH1 : Rat := ((62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981 : Rat) / 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695)
def q11EdgeS000G003082P02LogH2 : Rat := ((8468600690615429843194440562958509957584817582824249553751984207853632281504 : Rat) / 42273603769889628099766129656212995923019232103947815013403973225130046752895)
def q11EdgeS000G003082P02LogH3 : Rat := ((1923329238006820965194824891194019780737623330315855 : Rat) / 13439278389915718077272166047228725712892293276978133)
def q11EdgeS000G003082P02LogH4 : Rat := ((48532034596583395537968212 : Rat) / 435969946638142886180795859)
def q11EdgeS000G003082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P02LogP1 : Rat := ((10103268285279921739729 : Rat) / 4403736834728716022028241)
def q11EdgeS000G003082P02LogP2 : Rat := ((102076030044343090095650416569902910016993441 : Rat) / 19392898109546490731994467600618651822355401554081)
def q11EdgeS000G003082P02LogP3 : Rat := ((1031301517034291985736924660972272809925949434820895229958702117489 : Rat) / 85401219737150763837911373042854537218220670917066292956371663081070801521)
def q11EdgeS000G003082P02LogP4 : Rat := ((10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481 : Rat) / 376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561)
def q11EdgeS000G003082P02LogP5 : Rat := ((105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649 : Rat) / 1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201)
def q11EdgeS000G003082P02LogP6 : Rat := ((1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121 : Rat) / 7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441)
theorem q11EdgeS000G003082P02LogH6_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 6 0 = q11EdgeS000G003082P02LogH6 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P02LogH5_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 5 1 = q11EdgeS000G003082P02LogH5 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403736834728716022028241 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH6)) = q11EdgeS000G003082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 5 0 q11EdgeS000G003082P02LogH6 q11EdgeS000G003082P02LogH5 q11EdgeS000G003082P02LogH6_exact hBridge32
theorem q11EdgeS000G003082P02LogH4_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 4 2 = q11EdgeS000G003082P02LogH4 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH4 = N3.frac (48532034596583395537968212) (435969946638142886180795859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48441105182015876242310651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (1 : Int) * (48441105182015876242310651 : Int) = (10103268285279921739729 : Int) * 4403736834728716022028241 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH5) = N3.frac (10103268285279921739729) (48441105182015876242310651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48441105182015876242310651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435969946638142886180795859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48441105182015876242310651 + (10103268285279921739729 : Int) * 9) * (435969946638142886180795859 : Int) = (48532034596583395537968212 : Int) * 9 * 48441105182015876242310651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH5)) = N3.frac (48532034596583395537968212) (435969946638142886180795859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435969946638142886180795859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435969946638142886180795859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48532034596583395537968212 : Int) * 435969946638142886180795859 = (48532034596583395537968212 : Int) * 435969946638142886180795859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH5)) = q11EdgeS000G003082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 4 1 q11EdgeS000G003082P02LogH5 q11EdgeS000G003082P02LogH4 q11EdgeS000G003082P02LogH5_exact hBridge32
theorem q11EdgeS000G003082P02LogH3_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 3 3 = q11EdgeS000G003082P02LogH3 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH3 = N3.frac (1923329238006820965194824891194019780737623330315855) (13439278389915718077272166047228725712892293276978133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH4 = N3.frac (48532034596583395537968212) (435969946638142886180795859) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435969946638142886180795859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1919896912845102582467452292461246530413184753854019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (48532034596583395537968212 : Int) * (1919896912845102582467452292461246530413184753854019 : Int) = (490332165959768961053228390396178617776939494548 : Int) * 4403736834728716022028241 * 435969946638142886180795859 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH4) = N3.frac (490332165959768961053228390396178617776939494548) (1919896912845102582467452292461246530413184753854019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1919896912845102582467452292461246530413184753854019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13439278389915718077272166047228725712892293276978133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1919896912845102582467452292461246530413184753854019 + (490332165959768961053228390396178617776939494548 : Int) * 7) * (13439278389915718077272166047228725712892293276978133 : Int) = (1923329238006820965194824891194019780737623330315855 : Int) * 7 * 1919896912845102582467452292461246530413184753854019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH4)) = N3.frac (1923329238006820965194824891194019780737623330315855) (13439278389915718077272166047228725712892293276978133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13439278389915718077272166047228725712892293276978133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13439278389915718077272166047228725712892293276978133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1923329238006820965194824891194019780737623330315855 : Int) * 13439278389915718077272166047228725712892293276978133 = (1923329238006820965194824891194019780737623330315855 : Int) * 13439278389915718077272166047228725712892293276978133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH4)) = q11EdgeS000G003082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 3 2 q11EdgeS000G003082P02LogH4 q11EdgeS000G003082P02LogH3 q11EdgeS000G003082P02LogH4_exact hBridge32
theorem q11EdgeS000G003082P02LogH2_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 2 4 = q11EdgeS000G003082P02LogH2 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH2 = N3.frac (8468600690615429843194440562958509957584817582824249553751984207853632281504) (42273603769889628099766129656212995923019232103947815013403973225130046752895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH3 = N3.frac (1923329238006820965194824891194019780737623330315855) (13439278389915718077272166047228725712892293276978133) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13439278389915718077272166047228725712892293276978133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8454720753977925619953225931242599184603846420789563002680794645026009350579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (1923329238006820965194824891194019780737623330315855 : Int) * (8454720753977925619953225931242599184603846420789563002680794645026009350579 : Int) = (2775987327500844648242926343182154596194232406937310214237912565524586185 : Int) * 4403736834728716022028241 * 13439278389915718077272166047228725712892293276978133 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH3) = N3.frac (2775987327500844648242926343182154596194232406937310214237912565524586185) (8454720753977925619953225931242599184603846420789563002680794645026009350579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8454720753977925619953225931242599184603846420789563002680794645026009350579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42273603769889628099766129656212995923019232103947815013403973225130046752895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8454720753977925619953225931242599184603846420789563002680794645026009350579 + (2775987327500844648242926343182154596194232406937310214237912565524586185 : Int) * 5) * (42273603769889628099766129656212995923019232103947815013403973225130046752895 : Int) = (8468600690615429843194440562958509957584817582824249553751984207853632281504 : Int) * 5 * 8454720753977925619953225931242599184603846420789563002680794645026009350579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH3)) = N3.frac (8468600690615429843194440562958509957584817582824249553751984207853632281504) (42273603769889628099766129656212995923019232103947815013403973225130046752895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42273603769889628099766129656212995923019232103947815013403973225130046752895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42273603769889628099766129656212995923019232103947815013403973225130046752895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8468600690615429843194440562958509957584817582824249553751984207853632281504 : Int) * 42273603769889628099766129656212995923019232103947815013403973225130046752895 = (8468600690615429843194440562958509957584817582824249553751984207853632281504 : Int) * 42273603769889628099766129656212995923019232103947815013403973225130046752895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH3)) = q11EdgeS000G003082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 2 3 q11EdgeS000G003082P02LogH3 q11EdgeS000G003082P02LogH2 q11EdgeS000G003082P02LogH3_exact hBridge32
theorem q11EdgeS000G003082P02LogH1_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 1 5 = q11EdgeS000G003082P02LogH1 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH1 = N3.frac (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981) (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH2 = N3.frac (8468600690615429843194440562958509957584817582824249553751984207853632281504) (42273603769889628099766129656212995923019232103947815013403973225130046752895) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42273603769889628099766129656212995923019232103947815013403973225130046752895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (8468600690615429843194440562958509957584817582824249553751984207853632281504 : Int) * (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) = (85560544778194514904776196433454392898527614944631313382209097287363558270619677993870435148672416 : Int) * 4403736834728716022028241 * 42273603769889628099766129656212995923019232103947815013403973225130046752895 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH2) = N3.frac (85560544778194514904776196433454392898527614944631313382209097287363558270619677993870435148672416) (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 + (85560544778194514904776196433454392898527614944631313382209097287363558270619677993870435148672416 : Int) * 3) * (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) = (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981 : Int) * 3 * 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH2)) = N3.frac (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981) (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981 : Int) * 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 = (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981 : Int) * 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH2)) = q11EdgeS000G003082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 1 4 q11EdgeS000G003082P02LogH2 q11EdgeS000G003082P02LogH1 q11EdgeS000G003082P02LogH2_exact hBridge32
theorem q11EdgeS000G003082P02LogH0_exact : hsum (q11EdgeS000G003082P02LogY ^ 2) 0 6 = q11EdgeS000G003082P02LogH0 := by
  have hBridge1 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt2 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge6 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge8 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P02LogH0 = N3.frac (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644) (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P02LogH1 = N3.frac (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981) (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695) := rfl
  have hInt19 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10103268285279921739729 : Int) * (62139502564174750432735960851323912131654820330910035998212478763774754097360828792902056779828174981 : Int) * (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) = (627812065519697130908509711658488327456677916213447718087685710135687134145292760134664597618073686815479619839372551520149 : Int) * 4403736834728716022028241 * 186161826058189667753493553964671373216268878147896214054490808999462171617270627344724559034038507695 := rfl
  have hBridge23 : ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH1) = N3.frac (627812065519697130908509711658488327456677916213447718087685710135687134145292760134664597618073686815479619839372551520149) (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 + (627812065519697130908509711658488327456677916213447718087685710135687134145292760134664597618073686815479619839372551520149 : Int) * 1) * (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) = (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644 : Int) * 1 * 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH1)) = N3.frac (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644) (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644 : Int) * 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 = (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644 : Int) * 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P02LogY ^ 2) * q11EdgeS000G003082P02LogH1)) = q11EdgeS000G003082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 0 5 q11EdgeS000G003082P02LogH1 q11EdgeS000G003082P02LogH0 q11EdgeS000G003082P02LogH1_exact hBridge32
theorem q11EdgeS000G003082P02LogP0_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P02LogP0 := by
  have hBridge1 : q11EdgeS000G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P02LogP1_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P02LogP1 := by
  have hBridge1 : q11EdgeS000G003082P02LogP1 = N3.frac (10103268285279921739729) (4403736834728716022028241) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10103268285279921739729 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 1 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP0 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10103268285279921739729 : Int) * 4403736834728716022028241 = (10103268285279921739729 : Int) * 4403736834728716022028241 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP0 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 0 q11EdgeS000G003082P02LogP0 q11EdgeS000G003082P02LogP1 q11EdgeS000G003082P02LogP0_exact hBridge19
theorem q11EdgeS000G003082P02LogP2_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P02LogP2 := by
  have hBridge1 : q11EdgeS000G003082P02LogP2 = N3.frac (102076030044343090095650416569902910016993441) (19392898109546490731994467600618651822355401554081) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP1 = N3.frac (10103268285279921739729) (4403736834728716022028241) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19392898109546490731994467600618651822355401554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10103268285279921739729 : Int) * (10103268285279921739729 : Int) * (19392898109546490731994467600618651822355401554081 : Int) = (102076030044343090095650416569902910016993441 : Int) * 4403736834728716022028241 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP1 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (102076030044343090095650416569902910016993441) (19392898109546490731994467600618651822355401554081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19392898109546490731994467600618651822355401554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19392898109546490731994467600618651822355401554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102076030044343090095650416569902910016993441 : Int) * 19392898109546490731994467600618651822355401554081 = (102076030044343090095650416569902910016993441 : Int) * 19392898109546490731994467600618651822355401554081 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP1 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 1 q11EdgeS000G003082P02LogP1 q11EdgeS000G003082P02LogP2 q11EdgeS000G003082P02LogP1_exact hBridge19
theorem q11EdgeS000G003082P02LogP3_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P02LogP3 := by
  have hBridge1 : q11EdgeS000G003082P02LogP3 = N3.frac (1031301517034291985736924660972272809925949434820895229958702117489) (85401219737150763837911373042854537218220670917066292956371663081070801521) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP2 = N3.frac (102076030044343090095650416569902910016993441) (19392898109546490731994467600618651822355401554081) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (19392898109546490731994467600618651822355401554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85401219737150763837911373042854537218220670917066292956371663081070801521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102076030044343090095650416569902910016993441 : Int) * (10103268285279921739729 : Int) * (85401219737150763837911373042854537218220670917066292956371663081070801521 : Int) = (1031301517034291985736924660972272809925949434820895229958702117489 : Int) * 19392898109546490731994467600618651822355401554081 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP2 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (1031301517034291985736924660972272809925949434820895229958702117489) (85401219737150763837911373042854537218220670917066292956371663081070801521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85401219737150763837911373042854537218220670917066292956371663081070801521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85401219737150763837911373042854537218220670917066292956371663081070801521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1031301517034291985736924660972272809925949434820895229958702117489 : Int) * 85401219737150763837911373042854537218220670917066292956371663081070801521 = (1031301517034291985736924660972272809925949434820895229958702117489 : Int) * 85401219737150763837911373042854537218220670917066292956371663081070801521 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP2 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 2 q11EdgeS000G003082P02LogP2 q11EdgeS000G003082P02LogP3 q11EdgeS000G003082P02LogP2_exact hBridge19
theorem q11EdgeS000G003082P02LogP4_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P02LogP4 := by
  have hBridge1 : q11EdgeS000G003082P02LogP4 = N3.frac (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481) (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP3 = N3.frac (1031301517034291985736924660972272809925949434820895229958702117489) (85401219737150763837911373042854537218220670917066292956371663081070801521) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (85401219737150763837911373042854537218220670917066292956371663081070801521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1031301517034291985736924660972272809925949434820895229958702117489 : Int) * (10103268285279921739729 : Int) * (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 : Int) = (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481 : Int) * 85401219737150763837911373042854537218220670917066292956371663081070801521 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP3 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481) (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481 : Int) * 376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 = (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481 : Int) * 376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP3 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 3 q11EdgeS000G003082P02LogP3 q11EdgeS000G003082P02LogP4 q11EdgeS000G003082P02LogP3_exact hBridge19
theorem q11EdgeS000G003082P02LogP5_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P02LogP5 := by
  have hBridge1 : q11EdgeS000G003082P02LogP5 = N3.frac (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649) (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP4 = N3.frac (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481) (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10419515909613633191758939221834783150106240236925300537606686247680234953915397037020481 : Int) * (10103268285279921739729 : Int) * (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 : Int) = (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649 : Int) * 376084497087251854047461725181154289325795713430093361726244058584772063873273994635807189967754561 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP4 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649) (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649 : Int) * 1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 = (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649 : Int) * 1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP4 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 4 q11EdgeS000G003082P02LogP4 q11EdgeS000G003082P02LogP5 q11EdgeS000G003082P02LogP4_exact hBridge19
theorem q11EdgeS000G003082P02LogP6_exact : (q11EdgeS000G003082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P02LogP6 := by
  have hBridge1 : q11EdgeS000G003082P02LogP6 = N3.frac (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121) (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441) := rfl
  have hBridge2 : q11EdgeS000G003082P02LogP5 = N3.frac (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649) (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201) := rfl
  have hBridge3 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hInt4 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge8 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge10 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge9.trans hBridge8
  have hInt11 : (1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (105271164637568995850474456124459565442884337329101468553994434242436415235635177816099470661627629860124389649 : Int) * (10103268285279921739729 : Int) * (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 : Int) = (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121 : Int) * 1656177152793555500167512943661266453722521959257982513653026191652149539174478304972977223125935917662010116816155698557201 * 4403736834728716022028241 := rfl
  have hBridge15 : (q11EdgeS000G003082P02LogP5 * (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121) (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121 : Int) * 7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 = (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121 : Int) * 7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 := rfl
  have hBridge19 : (q11EdgeS000G003082P02LogP5 * (q11EdgeS000G003082P02LogY ^ 2)) = q11EdgeS000G003082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02LogY ^ 2) 5 q11EdgeS000G003082P02LogP5 q11EdgeS000G003082P02LogP6 q11EdgeS000G003082P02LogP5_exact hBridge19
def q11EdgeS000G003082P02LogPositive : QI := ⟨((354709148101 : Rat) / 274877906944), ((709418296203 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082P02LogPositive_exact : logPos q11EdgeS000G003082P02LogArgument q11EdgeS000G003082P02LogK = q11EdgeS000G003082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P02LogArgument q11EdgeS000G003082P02LogK q11EdgeS000G003082P02LogDown q11EdgeS000G003082P02LogUp q11EdgeS000G003082P02LogY q11EdgeS000G003082P02LogH0 q11EdgeS000G003082P02LogP6 q11EdgeS000G003082P02LogPositive
    q11EdgeS000G003082P02LogDown_exact q11EdgeS000G003082P02LogUp_exact q11EdgeS000G003082P02LogY_exact q11EdgeS000G003082P02LogH0_exact q11EdgeS000G003082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02LogDown = N3.frac (998996612553) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P02LogUp = N3.frac (499498306277) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P02LogY = N3.frac (-100515015223) (2098508240329) := rfl
  have hBridge7 : q11EdgeS000G003082P02LogH0 = N3.frac (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644) (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495) := rfl
  have hBridge8 : q11EdgeS000G003082P02LogP6 = N3.frac (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121) (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998996612553 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998996612552 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098508240329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098508240328 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100515015223 : Int) * 1 < (0 : Int) * 2098508240329 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100515015222 rfl
  have hBridge16 : q11EdgeS000G003082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P02LogY) = N3.frac (100515015223) (2098508240329) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100515015223) (2098508240329))
  have hInt18 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100515015223 : Int) * (820435502698329669713827416823985382920105047748914791976335650577949709025512053721758390044956352929510487443836443337334644 : Int) * (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) = (-82466087043212264327957924855657657075743843067241312197231256173600223750827764575212538381696759469080307291355370459574368665905285612 : Int) * 2098508240329 * 819807690632809972582918907112326894592648369832701344258247964867814021891366760961623725447338279242695007823997070785814495 := rfl
  have hBridge22 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0) = N3.frac (-82466087043212264327957924855657657075743843067241312197231256173600223750827764575212538381696759469080307291355370459574368665905285612) (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-82466087043212264327957924855657657075743843067241312197231256173600223750827764575212538381696759469080307291355370459574368665905285612 : Int) * (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) = (-164932174086424528655915849711315314151487686134482624394462512347200447501655529150425076763393518938160614582710740919148737331810571224 : Int) * 1 * 1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) = N3.frac (-164932174086424528655915849711315314151487686134482624394462512347200447501655529150425076763393518938160614582710740919148737331810571224) (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15305193545701218363856447598874559913751784387792610827008784635891355681354819856855547541849139022620144098265571188598579474374337852669437124163141929362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100515015223 : Int) * (1063582819037232042824041471836612732012409104769039986877384157846128743184609585372154584791545229898032532928944870039892359665121 : Int) * (15305193545701218363856447598874559913751784387792610827008784635891355681354819856855547541849139022620144098265571188598579474374337852669437124163141929362089 : Int) = (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 2098508240329 * 7293368332593109180468747970463219068165005306038886023779440167491512859749415196958192521583757842675465390607826765116063813335873705257375913441 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) = N3.frac (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983) (15305193545701218363856447598874559913751784387792610827008784635891355681354819856855547541849139022620144098265571188598579474374337852669437124163141929362089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098508240329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100515015223 : Int) * (-100515015223 : Int) * (4403736834728716022028241 : Int) = (10103268285279921739729 : Int) * 2098508240329 * 2098508240329 := rfl
  have hBridge37 : (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) = N3.frac (10103268285279921739729) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P02LogY ^ 2) = (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogY) := pow_two q11EdgeS000G003082P02LogY
  have hBridge39 : (q11EdgeS000G003082P02LogY ^ 2) = N3.frac (10103268285279921739729) (4403736834728716022028241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403736834728716022028241 - (10103268285279921739729 : Int) * 1) * (4403736834728716022028241 : Int) = (4393633566443436100288512 : Int) * 1 * 4403736834728716022028241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2)) = N3.frac (4393633566443436100288512) (4403736834728716022028241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15305193545701218363856447598874559913751784387792610827008784635891355681354819856855547541849139022620144098265571188598579474374337852669437124163141929362089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403736834728716022028241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15270079622605066793135866470705036014163840958760141360739735799408227787210790796544170157687559038720064545943618817104945209181859047610277424774632647426048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393633566443436100288512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 4403736834728716022028241 * (15270079622605066793135866470705036014163840958760141360739735799408227787210790796544170157687559038720064545943618817104945209181859047610277424774632647426048 : Int) = (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 15305193545701218363856447598874559913751784387792610827008784635891355681354819856855547541849139022620144098265571188598579474374337852669437124163141929362089 * (4393633566443436100288512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))) = N3.frac (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983) (15270079622605066793135866470705036014163840958760141360739735799408227787210790796544170157687559038720064545943618817104945209181859047610277424774632647426048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15270079622605066793135866470705036014163840958760141360739735799408227787210790796544170157687559038720064545943618817104945209181859047610277424774632647426048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * (7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 : Int) = (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 1 * 15270079622605066793135866470705036014163840958760141360739735799408227787210790796544170157687559038720064545943618817104945209181859047610277424774632647426048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2)))) = N3.frac (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983) (7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G003082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G003082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499498306277 : Int) * 1099511627776 - (998996612553 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998996612553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998996612553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998996612553 : Int) = (1 : Int) * 1099511627776 * (998996612553 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) / q11EdgeS000G003082P02LogDown) = N3.frac (1) (998996612553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-164932174086424528655915849711315314151487686134482624394462512347200447501655529150425076763393518938160614582710740919148737331810571224 : Int) * 7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 - (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855) * (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) = (-40258418680700398886351867949374061808947543142539285719463631634158006641636840326941239168109551530325793755847789103110310853025885747970544914568685005032881 : Int) * 1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 * 7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) = N3.frac (-40258418680700398886351867949374061808947543142539285719463631634158006641636840326941239168109551530325793755847789103110310853025885747970544914568685005032881) (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40258418680700398886351867949374061808947543142539285719463631634158006641636840326941239168109551530325793755847789103110310853025885747970544914568685005032881 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320) * (40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000 : Int) = (51678111684103133005123670323003282891578798629454716427199300904135047715413389298730253566134566801177424188270768216243827572712301476944819595956823493278873128414827096863 : Int) * 419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogK : Rat) * L2.lo)) = N3.frac (51678111684103133005123670323003282891578798629454716427199300904135047715413389298730253566134566801177424188270768216243827572712301476944819595956823493278873128414827096863) (40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-164932174086424528655915849711315314151487686134482624394462512347200447501655529150425076763393518938160614582710740919148737331810571224 : Int) * 7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 + (106906043246448632988241916452040454526982920590763856180075988860322665512818889972993836210631413064893774785102142389387537149021028497136983 : Int) * 1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855) * (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) = (-40258418680700387126687110840024433102336733418089287751342366650133826833278065691448032758031654501003810586392351964795084491790222915341458522255550319964751 : Int) * 1720373194278039272037623890806792914316239595837472506059968784499301816168084345942337375987111270730390727596368980353990029157471768855 * 7635039811302533396567933235352518007081920479380070680369867899704113893605395398272085078843779519360032272971809408552472604590929523805138712387316323713024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) = N3.frac (-40258418680700387126687110840024433102336733418089287751342366650133826833278065691448032758031654501003810586392351964795084491790222915341458522255550319964751) (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998996612553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40258418680700387126687110840024433102336733418089287751342366650133826833278065691448032758031654501003810586392351964795084491790222915341458522255550319964751 : Int) * 998996612553 + (1 : Int) * 419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320) * (46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480 : Int) = (-4473157631142226462688127287184745852741211284500340824419510275963619220919375805295942317953474607052133194831821632302367890161972201910645873178850601731479 : Int) * 419927189621639336811236327944388490389505626365903887420342734483726264148296746904964679336407873564801775013449517470385993252501123809282629181302397804216320 * 998996612553 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) / q11EdgeS000G003082P02LogDown)) = N3.frac (-4473157631142226462688127287184745852741211284500340824419510275963619220919375805295942317953474607052133194831821632302367890161972201910645873178850601731479) (46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4473157631142226462688127287184745852741211284500340824419510275963619220919375805295942317953474607052133194831821632302367890161972201910645873178850601731479 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480) * (4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000 : Int) = (5742012409349246858626515643544615972530581344548501784050585342531843814432104370554806968566640946513077543231501056784306428702023583524538840918691988520643572843018236953 : Int) * 46658576624626592979026258660487610043278402929544876380038081609302918238699638544996075481823097062755752779272168607820665916944569312142514353478044200468480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) / q11EdgeS000G003082P02LogDown)) + ((q11EdgeS000G003082P02LogK : Rat) * L2.hi)) = N3.frac (5742012409349246858626515643544615972530581344548501784050585342531843814432104370554806968566640946513077543231501056784306428702023583524538840918691988520643572843018236953) (4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418836592404 : Int) * 40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000 ≤ (51678111684103133005123670323003282891578798629454716427199300904135047715413389298730253566134566801177424188270768216243827572712301476944819595956823493278873128414827096863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20362592805648936450197008182140685742121896030493698559195759302075771160184089326566037052174076814926047813938533952382749263968702057464704975775643206372019845429553266688 rfl
  have hInt115 : (51678111684103133005123670323003282891578798629454716427199300904135047715413389298730253566134566801177424188270768216243827572712301476944819595956823493278873128414827096863 : Int) * 1099511627776 < ((1418836592404 : Int)+1) * 40047377550281461411594040674628113783789217602339161626848481605885149397687601747986286100045001369934251309723808047331427884340393429687750738268127232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19684784744632524961397032492487428041667321571845463067652722303809378237503512421420249047870924555008203495785274094948678620371691372223045762492484025627980154570446733311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogK : Rat) * L2.lo))) = N3.frac (1418836592404) 1099511627776 := root129_rdn_cert (1418836592404 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418836592406 : Int)-1) * 4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000 < (5742012409349246858626515643544615972530581344548501784050585342531843814432104370554806968566640946513077543231501056784306428702023583524538840918691988520643572843018236953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2710359089251448425055527593008303674775184838806257921415499164238285187441500801368045869675024476063621302994736988840762200070927256761490999562579515739409829046704406527 rfl
  have hInt119 : (5742012409349246858626515643544615972530581344548501784050585342531843814432104370554806968566640946513077543231501056784306428702023583524538840918691988520643572843018236953 : Int) * 1099511627776 ≤ (1418836592406 : Int) * 4449708616697940156843782297180901531532135289148795736316497956209461044187511305331809566671666818881583478858200894147936431593377047743083415363125248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1739349527446491731788254704172597856756950450342537814900998791971175856746010503963763696996642342817962175863463905307174231522449790981592415800545732260590170953295593472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) / q11EdgeS000G003082P02LogDown)) + ((q11EdgeS000G003082P02LogK : Rat) * L2.hi))) = N3.frac (1418836592406) 1099511627776 := root129_rup_cert (1418836592406 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P02LogPositive.lo = N3.frac (354709148101) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G003082P02LogPositive.hi = N3.frac (709418296203) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418836592404 : Int) * 274877906944 = (354709148101 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogK : Rat) * L2.lo))) = q11EdgeS000G003082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418836592406 : Int) * 549755813888 = (709418296203 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P02LogY * q11EdgeS000G003082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P02LogY) * q11EdgeS000G003082P02LogP6) / ((1 : Rat) - (q11EdgeS000G003082P02LogY ^ 2))))) + ((q11EdgeS000G003082P02LogUp - q11EdgeS000G003082P02LogDown) / q11EdgeS000G003082P02LogDown)) + ((q11EdgeS000G003082P02LogK : Rat) * L2.hi))) = q11EdgeS000G003082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P02LogValue : QI := ⟨((354709148101 : Rat) / 274877906944), ((709418296203 : Rat) / 549755813888)⟩
theorem q11EdgeS000G003082P02LogValue_exact : logI q11EdgeS000G003082P02LogArgument = q11EdgeS000G003082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P02LogArgument q11EdgeS000G003082P02LogK q11EdgeS000G003082P02LogPositive q11EdgeS000G003082P02LogValue q11EdgeS000G003082P02LogK_exact q11EdgeS000G003082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02LogArgument = N3.frac (90859522145765123378638472967163660271906441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (90859522145765123378638472967163660271906441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90859522145765123378638472967163660271906440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P02LogPositive.lo = N3.frac (354709148101) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G003082P02LogPositive.hi = N3.frac (709418296203) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G003082P02LogValue.lo = N3.frac (354709148101) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G003082P02LogValue.hi = N3.frac (709418296203) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354709148101 : Int) * 274877906944 = (354709148101 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G003082P02LogPositive.lo = q11EdgeS000G003082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709418296203 : Int) * 549755813888 = (709418296203 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G003082P02LogPositive.hi = q11EdgeS000G003082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P02AtanMagnitude : Rat := ((9531976572008919593021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082P02AtanReduced : Rat := ((30737215850000000000 : Rat) / 9531976572008919593021)
def q11EdgeS000G003082P02AtanRatio : Rat := ((30737215850000000000 : Rat) / 9531976572008919593021)
def q11EdgeS000G003082P02AtanDown : Rat := ((1772765909 : Rat) / 549755813888)
def q11EdgeS000G003082P02AtanUp : Rat := ((3545531819 : Rat) / 1099511627776)
def q11EdgeS000G003082P02AtanIndex : Nat := 0
theorem q11EdgeS000G003082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P02AtanArgument = q11EdgeS000G003082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P02AtanArgument = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (9531976572008919593021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531976572008919593021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P02AtanMagnitude = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531976572008919593021 : Int) * 30737215850000000000 = (9531976572008919593021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P02AtanArgument = q11EdgeS000G003082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P02AtanMagnitude = q11EdgeS000G003082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P02AtanMagnitude = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (9531976572008919593021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9501239356158919593020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (9531976572008919593021 : Int) = (30737215850000000000 : Int) * 1 * (9531976572008919593021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P02AtanMagnitude) = N3.frac (30737215850000000000) (9531976572008919593021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P02AtanReduced = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hInt14 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 9531976572008919593021 = (30737215850000000000 : Int) * 9531976572008919593021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P02AtanMagnitude) = q11EdgeS000G003082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P02AtanIndex_exact : atIdx q11EdgeS000G003082P02AtanReduced = q11EdgeS000G003082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P02AtanReduced = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9531976572008919593021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9531976572008919593020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 9531976572008919593021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9286078845208919593020 rfl
  have hBridge13 : q11EdgeS000G003082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P02AtanIndex]
theorem q11EdgeS000G003082P02AtanRatio_exact : (q11EdgeS000G003082P02AtanReduced - (q11EdgeS000G003082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P02AtanReduced * ((q11EdgeS000G003082P02AtanIndex : Rat) / 4)) = q11EdgeS000G003082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P02AtanReduced = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 9531976572008919593021) * (9531976572008919593021 : Int) = (30737215850000000000 : Int) * 9531976572008919593021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P02AtanReduced - ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (9531976572008919593021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9531976572008919593021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P02AtanReduced * ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P02AtanReduced * ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (9531976572008919593021 : Int) = (30737215850000000000 : Int) * 9531976572008919593021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P02AtanReduced - ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P02AtanReduced * ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (9531976572008919593021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P02AtanRatio = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hInt35 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9531976572008919593021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 9531976572008919593021 = (30737215850000000000 : Int) * 9531976572008919593021 := rfl
  have hBridge38 : ((q11EdgeS000G003082P02AtanReduced - ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P02AtanReduced * ((q11EdgeS000G003082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P02AtanDown_exact : rdn q11EdgeS000G003082P02AtanRatio = q11EdgeS000G003082P02AtanDown := by
  have hBridge1 : q11EdgeS000G003082P02AtanRatio = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hInt2 : 0 < (9531976572008919593021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3545531818 : Int) * 9531976572008919593021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8047574852740433757822 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((3545531818 : Int)+1) * 9531976572008919593021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1484401719268485835198 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P02AtanRatio) = N3.frac (3545531818) 1099511627776 := root129_rdn_cert (3545531818 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3545531818 : Int) * 549755813888 = (1772765909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P02AtanRatio) = q11EdgeS000G003082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P02AtanUp_exact : rup q11EdgeS000G003082P02AtanRatio = q11EdgeS000G003082P02AtanUp := by
  have hBridge1 : q11EdgeS000G003082P02AtanRatio = N3.frac (30737215850000000000) (9531976572008919593021) := rfl
  have hInt2 : 0 < (9531976572008919593021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3545531819 : Int)-1) * 9531976572008919593021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8047574852740433757821 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (3545531819 : Int) * 9531976572008919593021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1484401719268485835199 rfl
  have hBridge5 : (rup q11EdgeS000G003082P02AtanRatio) = N3.frac (3545531819) 1099511627776 := root129_rup_cert (3545531819 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P02AtanUp = N3.frac (3545531819) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3545531819 : Int) * 1099511627776 = (3545531819 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P02AtanRatio) = q11EdgeS000G003082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P02AtanH0 : Rat := ((8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G003082P02AtanH1 : Rat := ((9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G003082P02AtanH2 : Rat := ((19131498776668577297694820415485697019243585196970489020960740112102029517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G003082P02AtanH3 : Rat := ((9042968245276112704329421835627320153879576929679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G003082P02AtanH4 : Rat := ((3324517719649517217075455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G003082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P02AtanP1 : Rat := ((3142698968112596281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G003082P02AtanP2 : Rat := ((9876556804175977456211353938495030961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G003082P02AtanP3 : Rat := ((31039044876989286007262147543500308077711991471188456041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G003082P02AtanP4 : Rat := ((97546374306114797101020687671685210108978959809633391762323604488348583521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G003082P02AtanP5 : Rat := ((306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G003082P02AtanP6 : Rat := ((963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G003082P02AtanH6_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 6 0 = q11EdgeS000G003082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P02AtanH5_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 5 1 = q11EdgeS000G003082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3142698968112596281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH6)) = q11EdgeS000G003082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 5 0 q11EdgeS000G003082P02AtanH6 q11EdgeS000G003082P02AtanH5 q11EdgeS000G003082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca4e5d7ac847e1c4 : q11EdgeS000G003082P02AtanH4 = N3.frac (3324517719649517217075455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanH4_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 4 2 = q11EdgeS000G003082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH4 = N3.frac (3324517719649517217075455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4e5d7ac847e1c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3142698968112596281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3142698968112596281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH5) = N3.frac (-3142698968112596281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3142698968112596281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324517719649517217075455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH5)) = N3.frac (3324517719649517217075455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324517719649517217075455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324517719649517217075455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH5)) = q11EdgeS000G003082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 4 1 q11EdgeS000G003082P02AtanH5 q11EdgeS000G003082P02AtanH4 q11EdgeS000G003082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_36e8551f4a2dee68 : q11EdgeS000G003082P02AtanH3 = N3.frac (9042968245276112704329421835627320153879576929679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanH3_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 3 3 = q11EdgeS000G003082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH3 = N3.frac (9042968245276112704329421835627320153879576929679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36e8551f4a2dee68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH4 = N3.frac (3324517719649517217075455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ca4e5d7ac847e1c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3142698968112596281 : Int) * (3324517719649517217075455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10447958407014579411152400668718605929382855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH4) = N3.frac (-10447958407014579411152400668718605929382855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10447958407014579411152400668718605929382855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042968245276112704329421835627320153879576929679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH4)) = N3.frac (9042968245276112704329421835627320153879576929679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042968245276112704329421835627320153879576929679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042968245276112704329421835627320153879576929679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH4)) = q11EdgeS000G003082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 3 2 q11EdgeS000G003082P02AtanH4 q11EdgeS000G003082P02AtanH3 q11EdgeS000G003082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a942bdce1d7c543 : q11EdgeS000G003082P02AtanH2 = N3.frac (19131498776668577297694820415485697019243585196970489020960740112102029517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanH2_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 2 4 = q11EdgeS000G003082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH2 = N3.frac (19131498776668577297694820415485697019243585196970489020960740112102029517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a942bdce1d7c543
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH3 = N3.frac (9042968245276112704329421835627320153879576929679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_36e8551f4a2dee68
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3142698968112596281 : Int) * (9042968245276112704329421835627320153879576929679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28419326973104214864566949243506990177774777164501989955407253923799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH3) = N3.frac (-28419326973104214864566949243506990177774777164501989955407253923799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28419326973104214864566949243506990177774777164501989955407253923799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131498776668577297694820415485697019243585196970489020960740112102029517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH3)) = N3.frac (19131498776668577297694820415485697019243585196970489020960740112102029517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131498776668577297694820415485697019243585196970489020960740112102029517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131498776668577297694820415485697019243585196970489020960740112102029517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH3)) = q11EdgeS000G003082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 2 3 q11EdgeS000G003082P02AtanH3 q11EdgeS000G003082P02AtanH2 q11EdgeS000G003082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_69ca748e41dee01b : q11EdgeS000G003082P02AtanH1 = N3.frac (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanH1_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 1 5 = q11EdgeS000G003082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH1 = N3.frac (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ca748e41dee01b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH2 = N3.frac (19131498776668577297694820415485697019243585196970489020960740112102029517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a942bdce1d7c543
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3142698968112596281 : Int) * (19131498776668577297694820415485697019243585196970489020960740112102029517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-60124541463883735963702672271973697892884055632198845698914177849330762857411650072166426277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH2) = N3.frac (-60124541463883735963702672271973697892884055632198845698914177849330762857411650072166426277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-60124541463883735963702672271973697892884055632198845698914177849330762857411650072166426277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH2)) = N3.frac (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH2)) = q11EdgeS000G003082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 1 4 q11EdgeS000G003082P02AtanH2 q11EdgeS000G003082P02AtanH1 q11EdgeS000G003082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f887666486549e97 : q11EdgeS000G003082P02AtanH0 = N3.frac (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanH0_exact : hsum (-q11EdgeS000G003082P02AtanDown ^ 2) 0 6 = q11EdgeS000G003082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge8 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (-3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P02AtanH0 = N3.frac (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f887666486549e97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P02AtanH1 = N3.frac (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_69ca748e41dee01b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3142698968112596281 : Int) * (9636912635179829652069700635709886980857277910170672290563805214863806072661516944898838811744603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30285915394370891665018405836950978006501072112557416195889736562092737465507552801334996177882201299090605419621443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH1) = N3.frac (-30285915394370891665018405836950978006501072112557416195889736562092737465507552801334996177882201299090605419621443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30285915394370891665018405836950978006501072112557416195889736562092737465507552801334996177882201299090605419621443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH1)) = N3.frac (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P02AtanDown ^ 2)) * q11EdgeS000G003082P02AtanH1)) = q11EdgeS000G003082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P02AtanDown ^ 2) 0 5 q11EdgeS000G003082P02AtanH1 q11EdgeS000G003082P02AtanH0 q11EdgeS000G003082P02AtanH1_exact hBridge33
theorem q11EdgeS000G003082P02AtanP0_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a5da033c0578bba : q11EdgeS000G003082P02AtanP1 = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP1_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP1 = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a5da033c0578bba
  have hBridge2 : q11EdgeS000G003082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP0 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3142698968112596281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3142698968112596281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP0 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 0 q11EdgeS000G003082P02AtanP0 q11EdgeS000G003082P02AtanP1 q11EdgeS000G003082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd69af335cb755dc : q11EdgeS000G003082P02AtanP2 = N3.frac (9876556804175977456211353938495030961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP2_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP2 = N3.frac (9876556804175977456211353938495030961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd69af335cb755dc
  have hBridge2 : q11EdgeS000G003082P02AtanP1 = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a5da033c0578bba
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3142698968112596281 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (9876556804175977456211353938495030961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP1 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (9876556804175977456211353938495030961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9876556804175977456211353938495030961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (9876556804175977456211353938495030961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP1 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 1 q11EdgeS000G003082P02AtanP1 q11EdgeS000G003082P02AtanP2 q11EdgeS000G003082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4482b27d4c8f4bd8 : q11EdgeS000G003082P02AtanP3 = N3.frac (31039044876989286007262147543500308077711991471188456041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP3_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP3 = N3.frac (31039044876989286007262147543500308077711991471188456041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4482b27d4c8f4bd8
  have hBridge2 : q11EdgeS000G003082P02AtanP2 = N3.frac (9876556804175977456211353938495030961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bd69af335cb755dc
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9876556804175977456211353938495030961 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (31039044876989286007262147543500308077711991471188456041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP2 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (31039044876989286007262147543500308077711991471188456041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31039044876989286007262147543500308077711991471188456041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (31039044876989286007262147543500308077711991471188456041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP2 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 2 q11EdgeS000G003082P02AtanP2 q11EdgeS000G003082P02AtanP3 q11EdgeS000G003082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6db185ec3f9c6f35 : q11EdgeS000G003082P02AtanP4 = N3.frac (97546374306114797101020687671685210108978959809633391762323604488348583521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP4_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP4 = N3.frac (97546374306114797101020687671685210108978959809633391762323604488348583521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6db185ec3f9c6f35
  have hBridge2 : q11EdgeS000G003082P02AtanP3 = N3.frac (31039044876989286007262147543500308077711991471188456041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4482b27d4c8f4bd8
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31039044876989286007262147543500308077711991471188456041 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (97546374306114797101020687671685210108978959809633391762323604488348583521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP3 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (97546374306114797101020687671685210108978959809633391762323604488348583521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97546374306114797101020687671685210108978959809633391762323604488348583521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (97546374306114797101020687671685210108978959809633391762323604488348583521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP3 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 3 q11EdgeS000G003082P02AtanP3 q11EdgeS000G003082P02AtanP4 q11EdgeS000G003082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f40feace47ab508 : q11EdgeS000G003082P02AtanP5 = N3.frac (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP5_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP5 = N3.frac (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f40feace47ab508
  have hBridge2 : q11EdgeS000G003082P02AtanP4 = N3.frac (97546374306114797101020687671685210108978959809633391762323604488348583521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6db185ec3f9c6f35
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97546374306114797101020687671685210108978959809633391762323604488348583521 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP4 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP4 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 4 q11EdgeS000G003082P02AtanP4 q11EdgeS000G003082P02AtanP5 q11EdgeS000G003082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_448fe015568cfda4 : q11EdgeS000G003082P02AtanP6 = N3.frac (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanP6_exact : (q11EdgeS000G003082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P02AtanP6 = N3.frac (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_448fe015568cfda4
  have hBridge2 : q11EdgeS000G003082P02AtanP5 = N3.frac (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f40feace47ab508
  have hBridge3 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1772765909 : Int) * (1772765909 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3142698968112596281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P02AtanDown ^ 2) = (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanDown) := pow_two q11EdgeS000G003082P02AtanDown
  have hBridge10 : (q11EdgeS000G003082P02AtanDown ^ 2) = N3.frac (3142698968112596281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306558889874952047910809588605099943366245648188422972331607280993426935239611464664082485401 : Int) * (3142698968112596281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P02AtanP5 * (q11EdgeS000G003082P02AtanDown ^ 2)) = N3.frac (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P02AtanP5 * (q11EdgeS000G003082P02AtanDown ^ 2)) = q11EdgeS000G003082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P02AtanDown ^ 2) 5 q11EdgeS000G003082P02AtanP5 q11EdgeS000G003082P02AtanP6 q11EdgeS000G003082P02AtanP5_exact hBridge19
def q11EdgeS000G003082P02AtanSeries : QI := ⟨((60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Rat) / (45045 * 2 ^ 507)), ((60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G003082P02AtanShifted : QI := ⟨((60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Rat) / (45045 * 2 ^ 507)), ((60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G003082P02AtanPositive : QI := ⟨((564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Rat) / (859165191650390625 * 2 ^ 507)), ((564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G003082P02AtanValue : QI := ⟨((215445413331 : Rat) / 137438953472), ((861781653325 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cd6413b5c90b6952 : q11EdgeS000G003082P02AtanSeries.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e350e1474a418eb2 : q11EdgeS000G003082P02AtanSeries.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanSeries_exact : atser q11EdgeS000G003082P02AtanRatio = q11EdgeS000G003082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P02AtanRatio q11EdgeS000G003082P02AtanDown q11EdgeS000G003082P02AtanUp q11EdgeS000G003082P02AtanH0 q11EdgeS000G003082P02AtanP6 q11EdgeS000G003082P02AtanSeries
    q11EdgeS000G003082P02AtanDown_exact q11EdgeS000G003082P02AtanUp_exact q11EdgeS000G003082P02AtanH0_exact q11EdgeS000G003082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02AtanDown = N3.frac (1772765909) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082P02AtanUp = N3.frac (3545531819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082P02AtanH0 = N3.frac (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f887666486549e97
  have hBridge7 : q11EdgeS000G003082P02AtanP6 = N3.frac (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_448fe015568cfda4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1772765909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1772765909 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1772765909 : Int) * (8737758608197045339223334914202010846436476479546304895668017655588969167309755917634426349687101010303978732525019894717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (15490000581683009931902468673186764767810819637020025105960063481438227856258852533893322957496605488106351224081384758901066802753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) = N3.frac (15490000581683009931902468673186764767810819637020025105960063481438227856258852533893322957496605488106351224081384758901066802753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1772765909 : Int) * (963422306875754840926196005801843130930032875852597825612485569698833722753311641073988588342736368301389393681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) = N3.frac (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat)) = N3.frac (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((15490000581683009931902468673186764767810819637020025105960063481438227856258852533893322957496605488106351224081384758901066802753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) - ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat))) = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((15490000581683009931902468673186764767810819637020025105960063481438227856258852533893322957496605488106351224081384758901066802753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1707922221599474480635678264137473711878585746560714734333341462716535820756628494148811116069037841499171354451856821029 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (60860350359387200225592107417693088315584120478865640119635120270643373271363749849299346439570704736244821967246845706605164412477866413429931150084298701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) + ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat))) = N3.frac (60860350359387200225592107417693088315584120478865640119635120270643373271363749849299346439570704736244821967246845706605164412477866413429931150084298701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3545531819 : Int) * 549755813888 - (1772765909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G003082P02AtanUp - q11EdgeS000G003082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((60860350359387200225592107417693088315584120478865640119635120270643373271363749849299346439570704736244821967246845706605164412477866413429931150084298701 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) + ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P02AtanUp - q11EdgeS000G003082P02AtanDown)) = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P02AtanSeries.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd6413b5c90b6952
  have hBridge52 : q11EdgeS000G003082P02AtanSeries.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e350e1474a418eb2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) - ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat))) = q11EdgeS000G003082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanH0) + ((q11EdgeS000G003082P02AtanDown * q11EdgeS000G003082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P02AtanUp - q11EdgeS000G003082P02AtanDown)) = q11EdgeS000G003082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_811bd996ff7c9ff6 : q11EdgeS000G003082P02AtanShifted.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf4be7f8db087f6e : q11EdgeS000G003082P02AtanShifted.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanShifted_exact : atanS q11EdgeS000G003082P02AtanReduced = q11EdgeS000G003082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P02AtanReduced q11EdgeS000G003082P02AtanRatio q11EdgeS000G003082P02AtanIndex q11EdgeS000G003082P02AtanSeries q11EdgeS000G003082P02AtanShifted
    q11EdgeS000G003082P02AtanIndex_exact q11EdgeS000G003082P02AtanRatio_exact q11EdgeS000G003082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02AtanSeries.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd6413b5c90b6952
  have hBridge5 : q11EdgeS000G003082P02AtanSeries.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e350e1474a418eb2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P02AtanSeries.lo) = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P02AtanSeries.hi) = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P02AtanShifted.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_811bd996ff7c9ff6
  have hBridge17 : q11EdgeS000G003082P02AtanShifted.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4be7f8db087f6e
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P02AtanSeries.lo) = q11EdgeS000G003082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P02AtanSeries.hi) = q11EdgeS000G003082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2fbd5288c5bbcbbf : q11EdgeS000G003082P02AtanPositive.lo = N3.frac (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1491ff8a45a8aee4 : q11EdgeS000G003082P02AtanPositive.hi = N3.frac (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P02AtanPositive_exact : atanP q11EdgeS000G003082P02AtanMagnitude = q11EdgeS000G003082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P02AtanMagnitude q11EdgeS000G003082P02AtanReduced q11EdgeS000G003082P02AtanShifted q11EdgeS000G003082P02AtanPositive
    q11EdgeS000G003082P02AtanReduced_exact q11EdgeS000G003082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02AtanMagnitude = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (9531976572008919593021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9501239356158919593020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P02AtanShifted.lo = N3.frac (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_811bd996ff7c9ff6
  have hBridge24 : q11EdgeS000G003082P02AtanShifted.hi = N3.frac (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cf4be7f8db087f6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (60860350376552625451298146243692117516760045313148550683153629241645659068034266203686106981357715040504465014231025896102693871501969692784611424940480461 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P02AtanShifted.hi) = N3.frac (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (60860350359387200225592107417681252414588436120714834869264647577820054672140084096190416383234079143006978531782394445570805980236277155943579782314567731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P02AtanShifted.lo) = N3.frac (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P02AtanPositive.lo = N3.frac (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fbd5288c5bbcbbf
  have hBridge46 : q11EdgeS000G003082P02AtanPositive.hi = N3.frac (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1491ff8a45a8aee4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P02AtanShifted.hi) = q11EdgeS000G003082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P02AtanShifted.lo) = q11EdgeS000G003082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P02AtanValue_exact : atanI q11EdgeS000G003082P02AtanArgument = q11EdgeS000G003082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P02AtanArgument q11EdgeS000G003082P02AtanMagnitude q11EdgeS000G003082P02AtanPositive q11EdgeS000G003082P02AtanValue
    q11EdgeS000G003082P02AtanMagnitude_exact q11EdgeS000G003082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02AtanArgument = N3.frac (9531976572008919593021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (9531976572008919593021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531976572008919593021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P02AtanPositive.lo = N3.frac (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fbd5288c5bbcbbf
  have hBridge10 : q11EdgeS000G003082P02AtanPositive.hi = N3.frac (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1491ff8a45a8aee4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1723563306648 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335364710535644114475147906394550566788416594286605121325244435440109343682079954162400158280082851515939032695919201366141174858196499528570530696490065742201263275114496 rfl
  have hInt13 : (564302388421113652132303270290832861086900977259058331363929896333681188550727536184984769937028848550080144353161257456760229147280790566030659040597660981038297600882471 : Int) * 1099511627776 < ((1723563306648 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24620347893754592885067254478494364392244150254434559930309421190482323454269082274896964055904337836750641831732027634371987546855764949181382206985134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P02AtanPositive.lo) = N3.frac (1723563306648) 1099511627776 := root129_rdn_cert (1723563306648 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1723563306650 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335364712514682902319129336741701798784640057431025460619955747773611516218400816272808296595490623566659892351021268933491542405162490641243110939903807210190240871350271 rfl
  have hInt17 : (564302388421441056637462151706828023284861026932602971070604703155137943437334708050449276326416260005335963737165729373268014370872448134236522117535068160856561559931097 : Int) * 1099511627776 ≤ (1723563306650 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24620345914715805041085824131343132396020687110014220635598108856980150917948220164488825740496565786029782176629960067021619999889773836508801963571392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G003082P02AtanPositive.hi) = N3.frac (1723563306650) 1099511627776 := root129_rup_cert (1723563306650 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P02AtanValue.lo = N3.frac (215445413331) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G003082P02AtanValue.hi = N3.frac (861781653325) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723563306648 : Int) * 137438953472 = (215445413331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P02AtanPositive.lo) = q11EdgeS000G003082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723563306650 : Int) * 549755813888 = (861781653325 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P02AtanPositive.hi) = q11EdgeS000G003082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P02 : EV := ⟨⟨((-733071309213 : Rat) / 1099511627776), ((-366535654605 : Rat) / 549755813888)⟩, ⟨((354709148101 : Rat) / 549755813888), ((709418296203 : Rat) / 1099511627776)⟩, ⟨((215445413331 : Rat) / 137438953472), ((861781653325 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G003082P02AtU_exact : edge q11EdgeS000G003082P02U q11EdgeS000G003082Y = q11EdgeS000G003082P02 := by
  refine q11Edge082_exact q11EdgeS000G003082P02U q11EdgeS000G003082Y q11EdgeS000G003082P02LogArgument q11EdgeS000G003082P02AtanArgument q11EdgeS000G003082P02LogValue q11EdgeS000G003082P02AtanValue q11EdgeS000G003082P02
    q11EdgeS000G003082P02LogArgument_exact q11EdgeS000G003082P02AtanArgument_exact q11EdgeS000G003082P02LogValue_exact q11EdgeS000G003082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P02U = N3.frac (9531976572008919593021) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (9531976572008919593021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9531976572008919593021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P02LogValue.lo = N3.frac (354709148101) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G003082P02LogValue.hi = N3.frac (709418296203) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354709148101 : Int) * (549755813888 : Int) = (354709148101 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) = N3.frac (354709148101) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709418296203 : Int) * (1099511627776 : Int) = (709418296203 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) = N3.frac (709418296203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P02AtanValue.lo = N3.frac (215445413331) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G003082P02AtanValue.hi = N3.frac (861781653325) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354709148101 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195046665787 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195046665787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9531976572008919593021 : Int) * (-195046665787 : Int) * (2748798878228533020521670901760000 : Int) = (-1859180248730137679042923044672527 : Int) * 5000036031976438645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1859180248730137679042923044672527) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073749561808020711141277696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (215445413331 : Int) * (1073749561808020711141277696 : Int) = (10347175271011585150546875 : Int) * 1000007206395287729 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.lo) = N3.frac (10347175271011585150546875) (1073749561808020711141277696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073749561808020711141277696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1859180248730137679042923044672527 : Int) * 1073749561808020711141277696 + (10347175271011585150546875 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (-1832691480036348021057523044672527 : Int) * 2748798878228533020521670901760000 * 1073749561808020711141277696 := rfl
  have hBridge57 : ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.lo)) = N3.frac (-1832691480036348021057523044672527) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709418296203 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390093331573 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390093331573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9531976572008919593021 : Int) * (-390093331573 : Int) * (5497597756457066041043341803520000 : Int) = (-3718360497450743381513837169752033 : Int) * 5000036031976438645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3718360497450743381513837169752033) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (861781653325 : Int) * (4294998247232082844565110784 : Int) = (41388701084094367501953125 : Int) * 1000007206395287729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.hi) = N3.frac (41388701084094367501953125) (4294998247232082844565110784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3718360497450743381513837169752033 : Int) * 4294998247232082844565110784 + (41388701084094367501953125 : Int) * 5497597756457066041043341803520000) * (5497597756457066041043341803520000 : Int) = (-3665382960063102591111337169752033 : Int) * 5497597756457066041043341803520000 * 4294998247232082844565110784 := rfl
  have hBridge77 : ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.hi)) = N3.frac (-3665382960063102591111337169752033) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-733071309213 : Int) * 2748798878228533020521670901760000 ≤ (-1832691480036348021057523044672527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244843286829196413007779277570048 rfl
  have hInt80 : (-1832691480036348021057523044672527 : Int) * 1099511627776 < ((-733071309213 : Int)+1) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503955591399336607513891624189951 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.lo))) = N3.frac (-733071309213) 1099511627776 := root129_rdn_cert (-733071309213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5497597756457066041043341803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-733071309210 : Int)-1) * 5497597756457066041043341803520000 < (-3665382960063102591111337169752033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42601989821555938941694107451391 rfl
  have hInt84 : (-3665382960063102591111337169752033 : Int) * 1099511627776 ≤ (-733071309210 : Int) * 5497597756457066041043341803520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5454995766635510102101647696068608 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.hi))) = N3.frac (-733071309210) 1099511627776 := root129_rup_cert (-733071309210 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P02.g.lo = N3.frac (-733071309213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-733071309213 : Int) * 1099511627776 = (-733071309213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.lo))) = q11EdgeS000G003082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P02.g.hi = N3.frac (-366535654605) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-733071309210 : Int) * 549755813888 = (-366535654605 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P02AtanValue.hi))) = q11EdgeS000G003082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P02.l.lo = N3.frac (354709148101) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354709148101 : Int) * 549755813888 = (354709148101 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.lo) = q11EdgeS000G003082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P02.l.hi = N3.frac (709418296203) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709418296203 : Int) * 1099511627776 = (709418296203 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P02LogValue.hi) = q11EdgeS000G003082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P02.a.lo = N3.frac (215445413331) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (215445413331 : Int) * 137438953472 = (215445413331 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G003082P02AtanValue.lo = q11EdgeS000G003082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P02.a.hi = N3.frac (861781653325) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (861781653325 : Int) * 549755813888 = (861781653325 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G003082P02AtanValue.hi = q11EdgeS000G003082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P02_exact : edge (q11EdgeS000G003082X - pinnedEdge 2) q11EdgeS000G003082Y = q11EdgeS000G003082P02 := by
  rw [q11EdgeS000G003082P02U_exact]
  exact q11EdgeS000G003082P02AtU_exact

end Li2Lean.P0.Q11Data
end
