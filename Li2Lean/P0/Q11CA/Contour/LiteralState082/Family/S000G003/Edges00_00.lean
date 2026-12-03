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
def q11EdgeS000G003082P00U : Rat := ((10781985580003029254271 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082P00LogArgument : Rat := ((116252157823831468642958660000741438371741441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082P00AtanArgument : Rat := ((10781985580003029254271 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082P00U_exact : q11EdgeS000G003082X - pinnedEdge 0 = q11EdgeS000G003082P00U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (8 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (10781985580003029254271 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 0) = N3.frac (10781985580003029254271) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P00U = N3.frac (10781985580003029254271) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10781985580003029254271 : Int) * 5000036031976438645000 = (10781985580003029254271 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 0) = q11EdgeS000G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P00LogArgument_exact : q11EdgeS000G003082P00U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P00LogArgument := by
  have hBridge1 : q11EdgeS000G003082P00U = N3.frac (10781985580003029254271) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10781985580003029254271 : Int) * (10781985580003029254271 : Int) * (25000360321062689776075068417449436025000000 : Int) = (116251213047393259151736160000741438371741441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082P00U * q11EdgeS000G003082P00U) = N3.frac (116251213047393259151736160000741438371741441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00U ^ 2) = (q11EdgeS000G003082P00U * q11EdgeS000G003082P00U) := pow_two q11EdgeS000G003082P00U
  have hBridge8 : (q11EdgeS000G003082P00U ^ 2) = N3.frac (116251213047393259151736160000741438371741441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116251213047393259151736160000741438371741441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P00U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P00LogArgument = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 = (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P00U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P00AtanArgument_exact : q11EdgeS000G003082P00U / q11EdgeS000G003082Y = q11EdgeS000G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P00U = N3.frac (10781985580003029254271) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10781985580003029254271 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (10781985580003029254271 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P00U / q11EdgeS000G003082Y) = N3.frac (10781985580003029254271) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P00AtanArgument = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10781985580003029254271 : Int) * 30737215850000000000 = (10781985580003029254271 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P00U / q11EdgeS000G003082Y) = q11EdgeS000G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P00LogK : Int := 2
def q11EdgeS000G003082P00LogDown : Rat := ((1278187570497 : Rat) / 1099511627776)
def q11EdgeS000G003082P00LogUp : Rat := ((639093785249 : Rat) / 549755813888)
def q11EdgeS000G003082P00LogY : Rat := ((178675942721 : Rat) / 2377699198273)
theorem q11EdgeS000G003082P00LogK_exact : logRed q11EdgeS000G003082P00LogArgument = q11EdgeS000G003082P00LogK := by
  have hBridge1 : q11EdgeS000G003082P00LogArgument = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7806176141778377936567566355278316810891839 : Int) * 116252157823831468642958660000741438371741441 + (36298869663494248741276451561062469516853389 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P00LogArgument.num = (116252157823831468642958660000741438371741441 : Int) ∧ q11EdgeS000G003082P00LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-7806176141778377936567566355278316810891839) (36298869663494248741276451561062469516853389) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116252157823831468642958660000741438371741441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116252157823831468642958660000741438371741441 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116252157823831468642958660000741438371741441 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (116252157823831468642958660000741438371741441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P00LogArgument / pow2z (2 : Int)) = N3.frac (116252157823831468642958660000741438371741441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (116252157823831468642958660000741438371741441 : Int) * 3 ≤ (4 : Int) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51249291665508630488325114676966661284775677 rfl
  have hBridge42 : (q11EdgeS000G003082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100001441284250759104300273669797744100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100001441284250759104300273669797744099999999 rfl
  have hInt45 : (2 : Int) * 100001441284250759104300273669797744100000000 ≤ (116252157823831468642958660000741438371741441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148753590902992887720275432662628826915224323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116252157823831468642958660000741438371741441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G003082P00LogDown_exact : rdn (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK) = q11EdgeS000G003082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogArgument = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116252157823831468642958660000741438371741441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK) = N3.frac (116252157823831468642958660000741438371741441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278187570497 : Int) * 100001441284250759104300273669797744100000000 ≤ (116252157823831468642958660000741438371741441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38518564258607390919963334458702976005865216 rfl
  have hInt18 : (116252157823831468642958660000741438371741441 : Int) * 1099511627776 < ((1278187570497 : Int)+1) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61482877025643368184336939211094768094134783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK)) = N3.frac (1278187570497) 1099511627776 := root129_rdn_cert (1278187570497 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P00LogDown = N3.frac (1278187570497) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278187570497 : Int) * 1099511627776 = (1278187570497 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK)) = q11EdgeS000G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P00LogUp_exact : rup (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK) = q11EdgeS000G003082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogArgument = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100001441284250759104300273669797744100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116252157823831468642958660000741438371741441 : Int) * 1 * (100001441284250759104300273669797744100000000 : Int) = (116252157823831468642958660000741438371741441 : Int) * 25000360321062689776075068417449436025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK) = N3.frac (116252157823831468642958660000741438371741441) (100001441284250759104300273669797744100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100001441284250759104300273669797744100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278187570498 : Int)-1) * 100001441284250759104300273669797744100000000 < (116252157823831468642958660000741438371741441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38518564258607390919963334458702976005865215 rfl
  have hInt18 : (116252157823831468642958660000741438371741441 : Int) * 1099511627776 ≤ (1278187570498 : Int) * 100001441284250759104300273669797744100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61482877025643368184336939211094768094134784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK)) = N3.frac (1278187570498) 1099511627776 := root129_rup_cert (1278187570498 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P00LogUp = N3.frac (639093785249) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278187570498 : Int) * 549755813888 = (639093785249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P00LogArgument / pow2z q11EdgeS000G003082P00LogK)) = q11EdgeS000G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P00LogY_exact : logCoordinate q11EdgeS000G003082P00LogDown = q11EdgeS000G003082P00LogY := by
  have hBridge1 : q11EdgeS000G003082P00LogDown = N3.frac (1278187570497) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278187570497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178675942721 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P00LogDown - (1 : Rat)) = N3.frac (178675942721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278187570497 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377699198273 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P00LogDown + (1 : Rat)) = N3.frac (2377699198273) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178675942721 : Int) * 1099511627776 * (2377699198273 : Int) = (178675942721 : Int) * 1099511627776 * (2377699198273 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P00LogDown - (1 : Rat)) / (q11EdgeS000G003082P00LogDown + (1 : Rat))) = N3.frac (178675942721) (2377699198273) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P00LogDown = ((q11EdgeS000G003082P00LogDown - (1 : Rat)) / (q11EdgeS000G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P00LogDown = N3.frac (178675942721) (2377699198273) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt23 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178675942721 : Int) * 2377699198273 = (178675942721 : Int) * 2377699198273 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P00LogDown = q11EdgeS000G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P00LogH0 : Rat := ((2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036 : Rat) / 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255)
def q11EdgeS000G003082P00LogH1 : Rat := ((169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341 : Rat) / 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095)
def q11EdgeS000G003082P00LogH2 : Rat := ((17961086218918840197392895813040903595662985088462382249775379582704540472736 : Rat) / 89443063758954646392667267869629781615498630394096632475881441516603874835055)
def q11EdgeS000G003082P00LogH3 : Rat := ((454021971034099263915319587402105159690456413936345 : Rat) / 3164192085967682137244514660155560291904227138748259)
def q11EdgeS000G003082P00LogH4 : Rat := ((62475314084713879283962388 : Rat) / 559691894269338629652070371)
def q11EdgeS000G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P00LogP1 : Rat := ((31925092507238072883841 : Rat) / 5653453477468066966182529)
def q11EdgeS000G003082P00LogP2 : Rat := ((1019211531595708542729121059656794370278913281 : Rat) / 31961536221895779164086006668237982746507344835841)
def q11EdgeS000G003082P00LogP3 : Rat := ((32538422430636795179408344893612267365394816724797719931319225192321 : Rat) / 180693058098898275540741955292181377001007334129488146415922104073947221889)
def q11EdgeS000G003082P00LogP4 : Rat := ((1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961 : Rat) / 1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281)
def q11EdgeS000G003082P00LogP5 : Rat := ((33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201 : Rat) / 5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649)
def q11EdgeS000G003082P00LogP6 : Rat := ((1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041 : Rat) / 32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321)
theorem q11EdgeS000G003082P00LogH6_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 6 0 = q11EdgeS000G003082P00LogH6 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P00LogH5_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 5 1 = q11EdgeS000G003082P00LogH5 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5653453477468066966182529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH6)) = q11EdgeS000G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 5 0 q11EdgeS000G003082P00LogH6 q11EdgeS000G003082P00LogH5 q11EdgeS000G003082P00LogH6_exact hBridge32
theorem q11EdgeS000G003082P00LogH4_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 4 2 = q11EdgeS000G003082P00LogH4 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH4 = N3.frac (62475314084713879283962388) (559691894269338629652070371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62187988252148736628007819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (1 : Int) * (62187988252148736628007819 : Int) = (31925092507238072883841 : Int) * 5653453477468066966182529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH5) = N3.frac (31925092507238072883841) (62187988252148736628007819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62187988252148736628007819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559691894269338629652070371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62187988252148736628007819 + (31925092507238072883841 : Int) * 9) * (559691894269338629652070371 : Int) = (62475314084713879283962388 : Int) * 9 * 62187988252148736628007819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH5)) = N3.frac (62475314084713879283962388) (559691894269338629652070371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559691894269338629652070371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559691894269338629652070371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62475314084713879283962388 : Int) * 559691894269338629652070371 = (62475314084713879283962388 : Int) * 559691894269338629652070371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH5)) = q11EdgeS000G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 4 1 q11EdgeS000G003082P00LogH5 q11EdgeS000G003082P00LogH4 q11EdgeS000G003082P00LogH5_exact hBridge32
theorem q11EdgeS000G003082P00LogH3_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 3 3 = q11EdgeS000G003082P00LogH3 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH3 = N3.frac (454021971034099263915319587402105159690456413936345) (3164192085967682137244514660155560291904227138748259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH4 = N3.frac (62475314084713879283962388) (559691894269338629652070371) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559691894269338629652070371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (62475314084713879283962388 : Int) * (3164192085967682137244514660155560291904227138748259 : Int) = (1994530181573244308960350237025117989852536972308 : Int) * 5653453477468066966182529 * 559691894269338629652070371 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH4) = N3.frac (1994530181573244308960350237025117989852536972308) (3164192085967682137244514660155560291904227138748259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3164192085967682137244514660155560291904227138748259 + (1994530181573244308960350237025117989852536972308 : Int) * 7) * (3164192085967682137244514660155560291904227138748259 : Int) = (454021971034099263915319587402105159690456413936345 : Int) * 7 * 3164192085967682137244514660155560291904227138748259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH4)) = N3.frac (454021971034099263915319587402105159690456413936345) (3164192085967682137244514660155560291904227138748259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454021971034099263915319587402105159690456413936345 : Int) * 3164192085967682137244514660155560291904227138748259 = (454021971034099263915319587402105159690456413936345 : Int) * 3164192085967682137244514660155560291904227138748259 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH4)) = q11EdgeS000G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 3 2 q11EdgeS000G003082P00LogH4 q11EdgeS000G003082P00LogH3 q11EdgeS000G003082P00LogH4_exact hBridge32
theorem q11EdgeS000G003082P00LogH2_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 2 4 = q11EdgeS000G003082P00LogH2 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH2 = N3.frac (17961086218918840197392895813040903595662985088462382249775379582704540472736) (89443063758954646392667267869629781615498630394096632475881441516603874835055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH3 = N3.frac (454021971034099263915319587402105159690456413936345) (3164192085967682137244514660155560291904227138748259) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3164192085967682137244514660155560291904227138748259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17888612751790929278533453573925956323099726078819326495176288303320774967011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (454021971034099263915319587402105159690456413936345 : Int) * (17888612751790929278533453573925956323099726078819326495176288303320774967011 : Int) = (14494693425582183771888447822989454512651801928611150919818255876753101145 : Int) * 5653453477468066966182529 * 3164192085967682137244514660155560291904227138748259 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH3) = N3.frac (14494693425582183771888447822989454512651801928611150919818255876753101145) (17888612751790929278533453573925956323099726078819326495176288303320774967011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17888612751790929278533453573925956323099726078819326495176288303320774967011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89443063758954646392667267869629781615498630394096632475881441516603874835055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17888612751790929278533453573925956323099726078819326495176288303320774967011 + (14494693425582183771888447822989454512651801928611150919818255876753101145 : Int) * 5) * (89443063758954646392667267869629781615498630394096632475881441516603874835055 : Int) = (17961086218918840197392895813040903595662985088462382249775379582704540472736 : Int) * 5 * 17888612751790929278533453573925956323099726078819326495176288303320774967011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH3)) = N3.frac (17961086218918840197392895813040903595662985088462382249775379582704540472736) (89443063758954646392667267869629781615498630394096632475881441516603874835055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89443063758954646392667267869629781615498630394096632475881441516603874835055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89443063758954646392667267869629781615498630394096632475881441516603874835055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17961086218918840197392895813040903595662985088462382249775379582704540472736 : Int) * 89443063758954646392667267869629781615498630394096632475881441516603874835055 = (17961086218918840197392895813040903595662985088462382249775379582704540472736 : Int) * 89443063758954646392667267869629781615498630394096632475881441516603874835055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH3)) = q11EdgeS000G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 2 3 q11EdgeS000G003082P00LogH3 q11EdgeS000G003082P00LogH2 q11EdgeS000G003082P00LogH3_exact hBridge32
theorem q11EdgeS000G003082P00LogH1_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 1 5 = q11EdgeS000G003082P00LogH1 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH1 = N3.frac (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341) (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH2 = N3.frac (17961086218918840197392895813040903595662985088462382249775379582704540472736) (89443063758954646392667267869629781615498630394096632475881441516603874835055) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89443063758954646392667267869629781615498630394096632475881441516603874835055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (17961086218918840197392895813040903595662985088462382249775379582704540472736 : Int) * (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) = (573409339069462874419973189994864184662346425239635084794022592987530426032757212505740960955458976 : Int) * 5653453477468066966182529 * 89443063758954646392667267869629781615498630394096632475881441516603874835055 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH2) = N3.frac (573409339069462874419973189994864184662346425239635084794022592987530426032757212505740960955458976) (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 + (573409339069462874419973189994864184662346425239635084794022592987530426032757212505740960955458976 : Int) * 3) * (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) = (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341 : Int) * 3 * 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH2)) = N3.frac (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341) (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341 : Int) * 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 = (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341 : Int) * 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH2)) = q11EdgeS000G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 1 4 q11EdgeS000G003082P00LogH2 q11EdgeS000G003082P00LogH1 q11EdgeS000G003082P00LogH2_exact hBridge32
theorem q11EdgeS000G003082P00LogH0_exact : hsum (q11EdgeS000G003082P00LogY ^ 2) 0 6 = q11EdgeS000G003082P00LogH0 := by
  have hBridge1 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt2 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge6 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge8 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P00LogH0 = N3.frac (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036) (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P00LogH1 = N3.frac (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341) (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095) := rfl
  have hInt19 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31925092507238072883841 : Int) * (169127475953556189218971534021703436500510835842315689771120222180595293143862046943408118615254710341 : Int) * (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) = (5399410315332964042375074806389374782531243368832756296799176192737229690478225682863550793450921859127660399312640994499781 : Int) * 5653453477468066966182529 * 505662199843460179033654682495125716947545468251228164058978598762823288153487869192707132962897754095 := rfl
  have hBridge23 : ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH1) = N3.frac (5399410315332964042375074806389374782531243368832756296799176192737229690478225682863550793450921859127660399312640994499781) (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 + (5399410315332964042375074806389374782531243368832756296799176192737229690478225682863550793450921859127660399312640994499781 : Int) * 1) * (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) = (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036 : Int) * 1 * 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH1)) = N3.frac (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036) (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036 : Int) * 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 = (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036 : Int) * 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P00LogY ^ 2) * q11EdgeS000G003082P00LogH1)) = q11EdgeS000G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 0 5 q11EdgeS000G003082P00LogH1 q11EdgeS000G003082P00LogH0 q11EdgeS000G003082P00LogH1_exact hBridge32
theorem q11EdgeS000G003082P00LogP0_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P00LogP0 := by
  have hBridge1 : q11EdgeS000G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P00LogP1_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P00LogP1 := by
  have hBridge1 : q11EdgeS000G003082P00LogP1 = N3.frac (31925092507238072883841) (5653453477468066966182529) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31925092507238072883841 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 1 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP0 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31925092507238072883841 : Int) * 5653453477468066966182529 = (31925092507238072883841 : Int) * 5653453477468066966182529 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP0 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 0 q11EdgeS000G003082P00LogP0 q11EdgeS000G003082P00LogP1 q11EdgeS000G003082P00LogP0_exact hBridge19
theorem q11EdgeS000G003082P00LogP2_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P00LogP2 := by
  have hBridge1 : q11EdgeS000G003082P00LogP2 = N3.frac (1019211531595708542729121059656794370278913281) (31961536221895779164086006668237982746507344835841) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP1 = N3.frac (31925092507238072883841) (5653453477468066966182529) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31961536221895779164086006668237982746507344835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31925092507238072883841 : Int) * (31925092507238072883841 : Int) * (31961536221895779164086006668237982746507344835841 : Int) = (1019211531595708542729121059656794370278913281 : Int) * 5653453477468066966182529 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP1 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (1019211531595708542729121059656794370278913281) (31961536221895779164086006668237982746507344835841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31961536221895779164086006668237982746507344835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31961536221895779164086006668237982746507344835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019211531595708542729121059656794370278913281 : Int) * 31961536221895779164086006668237982746507344835841 = (1019211531595708542729121059656794370278913281 : Int) * 31961536221895779164086006668237982746507344835841 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP1 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 1 q11EdgeS000G003082P00LogP1 q11EdgeS000G003082P00LogP2 q11EdgeS000G003082P00LogP1_exact hBridge19
theorem q11EdgeS000G003082P00LogP3_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P00LogP3 := by
  have hBridge1 : q11EdgeS000G003082P00LogP3 = N3.frac (32538422430636795179408344893612267365394816724797719931319225192321) (180693058098898275540741955292181377001007334129488146415922104073947221889) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP2 = N3.frac (1019211531595708542729121059656794370278913281) (31961536221895779164086006668237982746507344835841) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (31961536221895779164086006668237982746507344835841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180693058098898275540741955292181377001007334129488146415922104073947221889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1019211531595708542729121059656794370278913281 : Int) * (31925092507238072883841 : Int) * (180693058098898275540741955292181377001007334129488146415922104073947221889 : Int) = (32538422430636795179408344893612267365394816724797719931319225192321 : Int) * 31961536221895779164086006668237982746507344835841 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP2 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (32538422430636795179408344893612267365394816724797719931319225192321) (180693058098898275540741955292181377001007334129488146415922104073947221889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180693058098898275540741955292181377001007334129488146415922104073947221889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180693058098898275540741955292181377001007334129488146415922104073947221889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32538422430636795179408344893612267365394816724797719931319225192321 : Int) * 180693058098898275540741955292181377001007334129488146415922104073947221889 = (32538422430636795179408344893612267365394816724797719931319225192321 : Int) * 180693058098898275540741955292181377001007334129488146415922104073947221889 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP2 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 2 q11EdgeS000G003082P00LogP2 q11EdgeS000G003082P00LogP3 q11EdgeS000G003082P00LogP2_exact hBridge19
theorem q11EdgeS000G003082P00LogP4_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P00LogP4 := by
  have hBridge1 : q11EdgeS000G003082P00LogP4 = N3.frac (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961) (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP3 = N3.frac (32538422430636795179408344893612267365394816724797719931319225192321) (180693058098898275540741955292181377001007334129488146415922104073947221889) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (180693058098898275540741955292181377001007334129488146415922104073947221889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32538422430636795179408344893612267365394816724797719931319225192321 : Int) * (31925092507238072883841 : Int) * (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 : Int) = (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961 : Int) * 180693058098898275540741955292181377001007334129488146415922104073947221889 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP3 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961) (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961 : Int) * 1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 = (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961 : Int) * 1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP3 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 3 q11EdgeS000G003082P00LogP3 q11EdgeS000G003082P00LogP4 q11EdgeS000G003082P00LogP3_exact hBridge19
theorem q11EdgeS000G003082P00LogP5_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P00LogP5 := by
  have hBridge1 : q11EdgeS000G003082P00LogP5 = N3.frac (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201) (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP4 = N3.frac (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961) (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1038792146137669993084321454874740500679209713348852244975270202453843403435848558318184961 : Int) * (31925092507238072883841 : Int) * (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 : Int) = (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201 : Int) * 1021539797663555917239706429283082256459687814648945785977734542955198561926238119581226531238177281 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP4 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201) (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201 : Int) * 5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 = (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201 : Int) * 5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP4 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 4 q11EdgeS000G003082P00LogP4 q11EdgeS000G003082P00LogP5 q11EdgeS000G003082P00LogP4_exact hBridge19
theorem q11EdgeS000G003082P00LogP6_exact : (q11EdgeS000G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P00LogP6 := by
  have hBridge1 : q11EdgeS000G003082P00LogP6 = N3.frac (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041) (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321) := rfl
  have hBridge2 : q11EdgeS000G003082P00LogP5 = N3.frac (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201) (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649) := rfl
  have hBridge3 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hInt4 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge8 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge10 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge9.trans hBridge8
  have hInt11 : (5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33163535361237485528597389303258871516847964648738280358799907348288238631207569278100826094380939789538106115201 : Int) * (31925092507238072883841 : Int) * (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 : Int) = (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041 : Int) * 5775227721473055710429837699771163681162100027801745786019553962714214141590457087875873747688886675176255597808172706923649 * 5653453477468066966182529 := rfl
  have hBridge15 : (q11EdgeS000G003082P00LogP5 * (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041) (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041 : Int) * 32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 = (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041 : Int) * 32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 := rfl
  have hBridge19 : (q11EdgeS000G003082P00LogP5 * (q11EdgeS000G003082P00LogY ^ 2)) = q11EdgeS000G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00LogY ^ 2) 5 q11EdgeS000G003082P00LogP5 q11EdgeS000G003082P00LogP6 q11EdgeS000G003082P00LogP5_exact hBridge19
def q11EdgeS000G003082P00LogPositive : QI := ⟨((844903970093 : Rat) / 549755813888), ((422451985047 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082P00LogPositive_exact : logPos q11EdgeS000G003082P00LogArgument q11EdgeS000G003082P00LogK = q11EdgeS000G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P00LogArgument q11EdgeS000G003082P00LogK q11EdgeS000G003082P00LogDown q11EdgeS000G003082P00LogUp q11EdgeS000G003082P00LogY q11EdgeS000G003082P00LogH0 q11EdgeS000G003082P00LogP6 q11EdgeS000G003082P00LogPositive
    q11EdgeS000G003082P00LogDown_exact q11EdgeS000G003082P00LogUp_exact q11EdgeS000G003082P00LogY_exact q11EdgeS000G003082P00LogH0_exact q11EdgeS000G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00LogDown = N3.frac (1278187570497) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P00LogUp = N3.frac (639093785249) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082P00LogY = N3.frac (178675942721) (2377699198273) := rfl
  have hBridge7 : q11EdgeS000G003082P00LogH0 = N3.frac (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036) (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255) := rfl
  have hBridge8 : q11EdgeS000G003082P00LogP6 = N3.frac (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041) (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278187570497 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278187570496 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377699198273 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377699198272 rfl
  have hInt15 : (0 : Int) * 2377699198273 ≤ (178675942721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178675942721 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178675942721 : Int) * (2864137132444495540705144736193115396957770757130696920376478387736273229777754484181421055899449826071374181314358130921706036 : Int) * (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) = (511752402221741875942772364834055742261369825456933205255998750162860784457775731775600489156273436258542265678282521895447366623935963956 : Int) * 2377699198273 * 2858737722129162576662769661386726022175239513761864164079679211543536000087276258498557505105998904212246520915045489927206255 := rfl
  have hBridge21 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0) = N3.frac (511752402221741875942772364834055742261369825456933205255998750162860784457775731775600489156273436258542265678282521895447366623935963956) (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (511752402221741875942772364834055742261369825456933205255998750162860784457775731775600489156273436258542265678282521895447366623935963956 : Int) * (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) = (1023504804443483751885544729668111484522739650913866410511997500325721568915551463551200978312546872517084531356565043790894733247871927912 : Int) * 1 * 6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) = N3.frac (1023504804443483751885544729668111484522739650913866410511997500325721568915551463551200978312546872517084531356565043790894733247871927912) (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77631834230178432974498946567673847201868740012979262956239294883049905805520006706710778852945778909175733311801730921550842097905050671819258003354830785389633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178675942721 : Int) * (1058748934274567725998358235331496434491049285707018650249064536584201748545683294487814050814536273874454843710693444423114379437367041 : Int) * (77631834230178432974498946567673847201868740012979262956239294883049905805520006706710778852945778909175733311801730921550842097905050671819258003354830785389633 : Int) = (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 2377699198273 * 32649981245131827686547403886219591491375349126830042630402861096035884992674422437059955440010377239506853854528809837813839819523660537101000728321 := rfl
  have hBridge31 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) = N3.frac (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561) (77631834230178432974498946567673847201868740012979262956239294883049905805520006706710778852945778909175733311801730921550842097905050671819258003354830785389633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377699198273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178675942721 : Int) * (178675942721 : Int) * (5653453477468066966182529 : Int) = (31925092507238072883841 : Int) * 2377699198273 * 2377699198273 := rfl
  have hBridge36 : (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) = N3.frac (31925092507238072883841) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082P00LogY ^ 2) = (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogY) := pow_two q11EdgeS000G003082P00LogY
  have hBridge38 : (q11EdgeS000G003082P00LogY ^ 2) = N3.frac (31925092507238072883841) (5653453477468066966182529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5653453477468066966182529 - (31925092507238072883841 : Int) * 1) * (5653453477468066966182529 : Int) = (5621528384960828893298688 : Int) * 1 * 5653453477468066966182529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2)) = N3.frac (5621528384960828893298688) (5653453477468066966182529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77631834230178432974498946567673847201868740012979262956239294883049905805520006706710778852945778909175733311801730921550842097905050671819258003354830785389633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5653453477468066966182529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77193446703123910275951311329768409354817126695290737989861525063546024702262413303745749516031746727911265792952217540936607668394260686515782822258742474571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5621528384960828893298688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 5653453477468066966182529 * (77193446703123910275951311329768409354817126695290737989861525063546024702262413303745749516031746727911265792952217540936607668394260686515782822258742474571776 : Int) = (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 77631834230178432974498946567673847201868740012979262956239294883049905805520006706710778852945778909175733311801730921550842097905050671819258003354830785389633 * (5621528384960828893298688 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))) = N3.frac (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561) (77193446703123910275951311329768409354817126695290737989861525063546024702262413303745749516031746727911265792952217540936607668394260686515782822258742474571776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77193446703123910275951311329768409354817126695290737989861525063546024702262413303745749516031746727911265792952217540936607668394260686515782822258742474571776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * (38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 : Int) = (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 1 * 77193446703123910275951311329768409354817126695290737989861525063546024702262413303745749516031746727911265792952217540936607668394260686515782822258742474571776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2)))) = N3.frac (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561) (38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G003082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G003082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G003082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639093785249 : Int) * 1099511627776 - (1278187570497 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278187570497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278187570497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278187570497 : Int) = (1 : Int) * 1099511627776 * (1278187570497 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) / q11EdgeS000G003082P00LogDown) = N3.frac (1) (1278187570497) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1023504804443483751885544729668111484522739650913866410511997500325721568915551463551200978312546872517084531356565043790894733247871927912 : Int) * 38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 - (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615) * (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) = (958943551720439823728738132619342491235555478756634741002474018259387318672979171583708149011564208902828446098948425558012812363111822490679400794119101709034011 : Int) * 6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 * 38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) = N3.frac (958943551720439823728738132619342491235555478756634741002474018259387318672979171583708149011564208902828446098948425558012812363111822490679400794119101709034011) (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((958943551720439823728738132619342491235555478756634741002474018259387318672979171583708149011564208902828446098948425558012812363111822490679400794119101709034011 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) * (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Int) = (933409008199336298305059713423263002437353158813818474356418026000210835686992688373098467271725622759947416286190821427846961536707440967077702585217964881688824409351387552043 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogK : Rat) * L2.lo)) = N3.frac (933409008199336298305059713423263002437353158813818474356418026000210835686992688373098467271725622759947416286190821427846961536707440967077702585217964881688824409351387552043) (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1023504804443483751885544729668111484522739650913866410511997500325721568915551463551200978312546872517084531356565043790894733247871927912 : Int) * 38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 + (189172963936362456697517878596129095376338450960175228339580587522551240616656553377711238375837066664968862399952868970934581748782453624769258561 : Int) * 6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615) * (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) = (958943551720502250806837132230052672135492201358108932691290876084739380266861613493111645674178853611492472330947865282604796809872230902656499003815275564359141 : Int) * 6797218389979292109083942323766886148330373411383334773174182586178090314243030017860287282617520698428275075407937187743242809644210797615 * 38596723351561955137975655664884204677408563347645368994930762531773012351131206651872874758015873363955632896476108770468303834197130343257891411129371237285888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) = N3.frac (958943551720502250806837132230052672135492201358108932691290876084739380266861613493111645674178853611492472330947865282604796809872230902656499003815275564359141) (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278187570497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((958943551720502250806837132230052672135492201358108932691290876084739380266861613493111645674178853611492472330947865282604796809872230902656499003815275564359141 : Int) * 1278187570497 + (1 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) * (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) = (958943551725484664577713861185913390522577687358720663260738876420987306422666217146471974535645516826597660286378695371235243586222855314374308287482304863395301 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 * 1278187570497 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) / q11EdgeS000G003082P00LogDown)) = N3.frac (958943551725484664577713861185913390522577687358720663260738876420987306422666217146471974535645516826597660286378695371235243586222855314374308287482304863395301) (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((958943551725484664577713861185913390522577687358720663260738876420987306422666217146471974535645516826597660286378695371235243586222855314374308287482304863395301 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520) * (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Int) = (933409008199817411821076926030893383495336001733310977503715855062322018807530846522650709512627055380843494668451669284685930774888378611840642778265322075410251770427045635797 : Int) * 6368459353007722597765983184705893771772412952361485884163575817742547037936649097559024335072619105052679427918557947127270132642526506637552082836346254152171520 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) / q11EdgeS000G003082P00LogDown)) + ((q11EdgeS000G003082P00LogK : Rat) * L2.hi)) = N3.frac (933409008199817411821076926030893383495336001733310977503715855062322018807530846522650709512627055380843494668451669284685930774888378611840642778265322075410251770427045635797) (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689807940186 : Int) * 607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 ≤ (933409008199336298305059713423263002437353158813818474356418026000210835686992688373098467271725622759947416286190821427846961536707440967077702585217964881688824409351387552043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323270962149074919241818121600988940879730862163244016859636311118453411742521552893418901534055431419900096908085857571747896464203547940991195456490694361785883711022844346368 rfl
  have hInt114 : (933409008199336298305059713423263002437353158813818474356418026000210835686992688373098467271725622759947416286190821427846961536707440967077702585217964881688824409351387552043 : Int) * 1099511627776 < ((1689807940186 : Int)+1) * 607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284072649854987981088342323107443616395317675316298322862384392935668276903475408467419448292053415726389673973429449580739871007350875070555138126992644390214116288977155653631 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogK : Rat) * L2.lo))) = N3.frac (1689807940186) 1099511627776 := root129_rdn_cert (1689807940186 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689807940188 : Int)-1) * 607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 < (933409008199817411821076926030893383495336001733310977503715855062322018807530846522650709512627055380843494668451669284685930774888378611840642778265322075410251770427045635797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244917255286132101561607552106429041096000579997940805090481967020457207231630503376780658279779638088119916133466631401573527999905138226680247796557320476226805669796325097471 rfl
  have hInt118 : (933409008199817411821076926030893383495336001733310977503715855062322018807530846522650709512627055380843494668451669284685930774888378611840642778265322075410251770427045635797 : Int) * 1099511627776 ≤ (1689807940188 : Int) * 607343612004062900330160444708432557275048537479542339722020704054121688645996961360838349826108847146289770881515307152487767471554423011546333583483338752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362426356717930798768552892602003516179047957481601534631538737033664481414366457984057691546329209058169854748048675750914239471649284784866085786926018275773194330203674902528 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) / q11EdgeS000G003082P00LogDown)) + ((q11EdgeS000G003082P00LogK : Rat) * L2.hi))) = N3.frac (1689807940188) 1099511627776 := root129_rup_cert (1689807940188 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082P00LogPositive.lo = N3.frac (844903970093) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G003082P00LogPositive.hi = N3.frac (422451985047) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689807940186 : Int) * 549755813888 = (844903970093 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogK : Rat) * L2.lo))) = q11EdgeS000G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689807940188 : Int) * 274877906944 = (422451985047 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082P00LogY * q11EdgeS000G003082P00LogP6) / ((1 : Rat) - (q11EdgeS000G003082P00LogY ^ 2))))) + ((q11EdgeS000G003082P00LogUp - q11EdgeS000G003082P00LogDown) / q11EdgeS000G003082P00LogDown)) + ((q11EdgeS000G003082P00LogK : Rat) * L2.hi))) = q11EdgeS000G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082P00LogValue : QI := ⟨((844903970093 : Rat) / 549755813888), ((422451985047 : Rat) / 274877906944)⟩
theorem q11EdgeS000G003082P00LogValue_exact : logI q11EdgeS000G003082P00LogArgument = q11EdgeS000G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P00LogArgument q11EdgeS000G003082P00LogK q11EdgeS000G003082P00LogPositive q11EdgeS000G003082P00LogValue q11EdgeS000G003082P00LogK_exact q11EdgeS000G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00LogArgument = N3.frac (116252157823831468642958660000741438371741441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (116252157823831468642958660000741438371741441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116252157823831468642958660000741438371741440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P00LogPositive.lo = N3.frac (844903970093) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G003082P00LogPositive.hi = N3.frac (422451985047) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G003082P00LogValue.lo = N3.frac (844903970093) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G003082P00LogValue.hi = N3.frac (422451985047) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (844903970093 : Int) * 549755813888 = (844903970093 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G003082P00LogPositive.lo = q11EdgeS000G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (422451985047 : Int) * 274877906944 = (422451985047 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G003082P00LogPositive.hi = q11EdgeS000G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P00AtanMagnitude : Rat := ((10781985580003029254271 : Rat) / 30737215850000000000)
def q11EdgeS000G003082P00AtanReduced : Rat := ((30737215850000000000 : Rat) / 10781985580003029254271)
def q11EdgeS000G003082P00AtanRatio : Rat := ((30737215850000000000 : Rat) / 10781985580003029254271)
def q11EdgeS000G003082P00AtanDown : Rat := ((783620187 : Rat) / 274877906944)
def q11EdgeS000G003082P00AtanUp : Rat := ((3134480749 : Rat) / 1099511627776)
def q11EdgeS000G003082P00AtanIndex : Nat := 0
theorem q11EdgeS000G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P00AtanArgument = q11EdgeS000G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P00AtanArgument = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (10781985580003029254271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781985580003029254271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P00AtanMagnitude = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781985580003029254271 : Int) * 30737215850000000000 = (10781985580003029254271 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P00AtanArgument = q11EdgeS000G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P00AtanMagnitude = q11EdgeS000G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P00AtanMagnitude = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (10781985580003029254271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10751248364153029254270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (10781985580003029254271 : Int) = (30737215850000000000 : Int) * 1 * (10781985580003029254271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P00AtanMagnitude) = N3.frac (30737215850000000000) (10781985580003029254271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P00AtanReduced = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hInt14 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 10781985580003029254271 = (30737215850000000000 : Int) * 10781985580003029254271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P00AtanMagnitude) = q11EdgeS000G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P00AtanIndex_exact : atIdx q11EdgeS000G003082P00AtanReduced = q11EdgeS000G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P00AtanReduced = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10781985580003029254271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10781985580003029254270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 10781985580003029254271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10536087853203029254270 rfl
  have hBridge13 : q11EdgeS000G003082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P00AtanIndex]
theorem q11EdgeS000G003082P00AtanRatio_exact : (q11EdgeS000G003082P00AtanReduced - (q11EdgeS000G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P00AtanReduced * ((q11EdgeS000G003082P00AtanIndex : Rat) / 4)) = q11EdgeS000G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P00AtanReduced = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 10781985580003029254271) * (10781985580003029254271 : Int) = (30737215850000000000 : Int) * 10781985580003029254271 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P00AtanReduced - ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (10781985580003029254271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10781985580003029254271 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P00AtanReduced * ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P00AtanReduced * ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (10781985580003029254271 : Int) = (30737215850000000000 : Int) * 10781985580003029254271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P00AtanReduced - ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P00AtanReduced * ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (10781985580003029254271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P00AtanRatio = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hInt35 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10781985580003029254271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 10781985580003029254271 = (30737215850000000000 : Int) * 10781985580003029254271 := rfl
  have hBridge38 : ((q11EdgeS000G003082P00AtanReduced - ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P00AtanReduced * ((q11EdgeS000G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P00AtanDown_exact : rdn q11EdgeS000G003082P00AtanRatio = q11EdgeS000G003082P00AtanDown := by
  have hBridge1 : q11EdgeS000G003082P00AtanRatio = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hInt2 : 0 < (10781985580003029254271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (3134480748 : Int) * 10781985580003029254271 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6802658470406753725292 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((3134480748 : Int)+1) * 10781985580003029254271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3979327109596275528978 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P00AtanRatio) = N3.frac (3134480748) 1099511627776 := root129_rdn_cert (3134480748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3134480748 : Int) * 274877906944 = (783620187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P00AtanRatio) = q11EdgeS000G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P00AtanUp_exact : rup q11EdgeS000G003082P00AtanRatio = q11EdgeS000G003082P00AtanUp := by
  have hBridge1 : q11EdgeS000G003082P00AtanRatio = N3.frac (30737215850000000000) (10781985580003029254271) := rfl
  have hInt2 : 0 < (10781985580003029254271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((3134480749 : Int)-1) * 10781985580003029254271 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6802658470406753725291 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (3134480749 : Int) * 10781985580003029254271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3979327109596275528979 rfl
  have hBridge5 : (rup q11EdgeS000G003082P00AtanRatio) = N3.frac (3134480749) 1099511627776 := root129_rup_cert (3134480749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P00AtanUp = N3.frac (3134480749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3134480749 : Int) * 1099511627776 = (3134480749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P00AtanRatio) = q11EdgeS000G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P00AtanH0 : Rat := ((135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331 : Rat) / (55 * 2 ^ 380))
def q11EdgeS000G003082P00AtanH1 : Rat := ((1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063 : Rat) / (165 * 2 ^ 304))
def q11EdgeS000G003082P00AtanH2 : Rat := ((4744923069071820343049862779122339581296900578844386080948012907194131 : Rat) / (55 * 2 ^ 228))
def q11EdgeS000G003082P00AtanH3 : Rat := ((62798501528675656483162840048359921338683259031 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G003082P00AtanH4 : Rat := ((831130974439680292375775 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P00AtanP1 : Rat := ((614060597473914969 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G003082P00AtanP2 : Rat := ((377070417370021426807348383842270961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G003082P00AtanP3 : Rat := ((231544085779973842406842918583910338448233660371915209 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G003082P00AtanP4 : Rat := ((142182099655602156547279523815908224170557807027947658531832497743863521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G003082P00AtanP5 : Rat := ((87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G003082P00AtanP6 : Rat := ((53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G003082P00AtanH6_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 6 0 = q11EdgeS000G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P00AtanH5_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 5 1 = q11EdgeS000G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-614060597473914969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH6)) = q11EdgeS000G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 5 0 q11EdgeS000G003082P00AtanH6 q11EdgeS000G003082P00AtanH5 q11EdgeS000G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69a3f805cd98eda0 : q11EdgeS000G003082P00AtanH4 = N3.frac (831130974439680292375775) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanH4_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 4 2 = q11EdgeS000G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH4 = N3.frac (831130974439680292375775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69a3f805cd98eda0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-614060597473914969 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-614060597473914969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH5) = N3.frac (-614060597473914969) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-614060597473914969 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831130974439680292375775 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH5)) = N3.frac (831130974439680292375775) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831130974439680292375775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831130974439680292375775 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH5)) = q11EdgeS000G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 4 1 q11EdgeS000G003082P00AtanH5 q11EdgeS000G003082P00AtanH4 q11EdgeS000G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_be15a1ebe42c2558 : q11EdgeS000G003082P00AtanH3 = N3.frac (62798501528675656483162840048359921338683259031) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanH3_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 3 3 = q11EdgeS000G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH3 = N3.frac (62798501528675656483162840048359921338683259031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be15a1ebe42c2558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH4 = N3.frac (831130974439680292375775) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69a3f805cd98eda0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-614060597473914969 : Int) * (831130974439680292375775 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-56707198082611914534658202552094593941775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH4) = N3.frac (-56707198082611914534658202552094593941775) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-56707198082611914534658202552094593941775 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798501528675656483162840048359921338683259031 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH4)) = N3.frac (62798501528675656483162840048359921338683259031) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798501528675656483162840048359921338683259031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798501528675656483162840048359921338683259031 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH4)) = q11EdgeS000G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 3 2 q11EdgeS000G003082P00AtanH4 q11EdgeS000G003082P00AtanH3 q11EdgeS000G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_705b7731b2bb621a : q11EdgeS000G003082P00AtanH2 = N3.frac (4744923069071820343049862779122339581296900578844386080948012907194131) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanH2_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 2 4 = q11EdgeS000G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH2 = N3.frac (4744923069071820343049862779122339581296900578844386080948012907194131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_705b7731b2bb621a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH3 = N3.frac (62798501528675656483162840048359921338683259031) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_be15a1ebe42c2558
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-614060597473914969 : Int) * (62798501528675656483162840048359921338683259031 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-5508869338452162306375238623083452647367904550935145244499333577 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH3) = N3.frac (-5508869338452162306375238623083452647367904550935145244499333577) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-5508869338452162306375238623083452647367904550935145244499333577 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4744923069071820343049862779122339581296900578844386080948012907194131 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH3)) = N3.frac (4744923069071820343049862779122339581296900578844386080948012907194131) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4744923069071820343049862779122339581296900578844386080948012907194131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4744923069071820343049862779122339581296900578844386080948012907194131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH3)) = q11EdgeS000G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 2 3 q11EdgeS000G003082P00AtanH3 q11EdgeS000G003082P00AtanH2 q11EdgeS000G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_43ae56e57900c156 : q11EdgeS000G003082P00AtanH1 = N3.frac (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanH1_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 1 5 = q11EdgeS000G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH1 = N3.frac (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_43ae56e57900c156
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH2 = N3.frac (4744923069071820343049862779122339581296900578844386080948012907194131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_705b7731b2bb621a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-614060597473914969 : Int) * (4744923069071820343049862779122339581296900578844386080948012907194131 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-2913670294762004304916500135565988063749922213572622904584546417131842704280713469846939 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH2) = N3.frac (-2913670294762004304916500135565988063749922213572622904584546417131842704280713469846939) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-2913670294762004304916500135565988063749922213572622904584546417131842704280713469846939 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH2)) = N3.frac (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH2)) = q11EdgeS000G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 1 4 q11EdgeS000G003082P00AtanH2 q11EdgeS000G003082P00AtanH1 q11EdgeS000G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_324efa4f3541d522 : q11EdgeS000G003082P00AtanH0 = N3.frac (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanH0_exact : hsum (-q11EdgeS000G003082P00AtanDown ^ 2) 0 6 = q11EdgeS000G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge8 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (-614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P00AtanH0 = N3.frac (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_324efa4f3541d522
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P00AtanH1 = N3.frac (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_43ae56e57900c156
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-614060597473914969 : Int) * (1792582918163463469903317456299846083761100936659383182691089841792604148263623459300980150063 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-366918179249663466669296658922622674167318019344244525539284413138657077472264678051730529725044045699240664349 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH1) = N3.frac (-366918179249663466669296658922622674167318019344244525539284413138657077472264678051730529725044045699240664349) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-366918179249663466669296658922622674167318019344244525539284413138657077472264678051730529725044045699240664349 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH1)) = N3.frac (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P00AtanDown ^ 2)) * q11EdgeS000G003082P00AtanH1)) = q11EdgeS000G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P00AtanDown ^ 2) 0 5 q11EdgeS000G003082P00AtanH1 q11EdgeS000G003082P00AtanH0 q11EdgeS000G003082P00AtanH1_exact hBridge33
theorem q11EdgeS000G003082P00AtanP0_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_885a798e4576b691 : q11EdgeS000G003082P00AtanP1 = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP1_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP1 = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_885a798e4576b691
  have hBridge2 : q11EdgeS000G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP0 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (614060597473914969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (614060597473914969 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP0 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 0 q11EdgeS000G003082P00AtanP0 q11EdgeS000G003082P00AtanP1 q11EdgeS000G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b8eab7055832b5c : q11EdgeS000G003082P00AtanP2 = N3.frac (377070417370021426807348383842270961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP2_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP2 = N3.frac (377070417370021426807348383842270961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2b8eab7055832b5c
  have hBridge2 : q11EdgeS000G003082P00AtanP1 = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_885a798e4576b691
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (614060597473914969 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (377070417370021426807348383842270961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP1 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (377070417370021426807348383842270961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (377070417370021426807348383842270961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (377070417370021426807348383842270961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP1 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 1 q11EdgeS000G003082P00AtanP1 q11EdgeS000G003082P00AtanP2 q11EdgeS000G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a6fea224d4ecd1a : q11EdgeS000G003082P00AtanP3 = N3.frac (231544085779973842406842918583910338448233660371915209) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP3_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP3 = N3.frac (231544085779973842406842918583910338448233660371915209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8a6fea224d4ecd1a
  have hBridge2 : q11EdgeS000G003082P00AtanP2 = N3.frac (377070417370021426807348383842270961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2b8eab7055832b5c
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (377070417370021426807348383842270961 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (231544085779973842406842918583910338448233660371915209 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP2 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (231544085779973842406842918583910338448233660371915209) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231544085779973842406842918583910338448233660371915209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (231544085779973842406842918583910338448233660371915209 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP2 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 2 q11EdgeS000G003082P00AtanP2 q11EdgeS000G003082P00AtanP3 q11EdgeS000G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7cff2a48733f976b : q11EdgeS000G003082P00AtanP4 = N3.frac (142182099655602156547279523815908224170557807027947658531832497743863521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP4_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP4 = N3.frac (142182099655602156547279523815908224170557807027947658531832497743863521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7cff2a48733f976b
  have hBridge2 : q11EdgeS000G003082P00AtanP3 = N3.frac (231544085779973842406842918583910338448233660371915209) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8a6fea224d4ecd1a
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231544085779973842406842918583910338448233660371915209 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (142182099655602156547279523815908224170557807027947658531832497743863521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP3 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (142182099655602156547279523815908224170557807027947658531832497743863521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142182099655602156547279523815908224170557807027947658531832497743863521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (142182099655602156547279523815908224170557807027947658531832497743863521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP3 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 3 q11EdgeS000G003082P00AtanP3 q11EdgeS000G003082P00AtanP4 q11EdgeS000G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c04e82e17287603 : q11EdgeS000G003082P00AtanP5 = N3.frac (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP5_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP5 = N3.frac (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c04e82e17287603
  have hBridge2 : q11EdgeS000G003082P00AtanP4 = N3.frac (142182099655602156547279523815908224170557807027947658531832497743863521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7cff2a48733f976b
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142182099655602156547279523815908224170557807027947658531832497743863521 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP4 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP4 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 4 q11EdgeS000G003082P00AtanP4 q11EdgeS000G003082P00AtanP5 q11EdgeS000G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_957ded2eb61d5b31 : q11EdgeS000G003082P00AtanP6 = N3.frac (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanP6_exact : (q11EdgeS000G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P00AtanP6 = N3.frac (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_957ded2eb61d5b31
  have hBridge2 : q11EdgeS000G003082P00AtanP5 = N3.frac (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c04e82e17287603
  have hBridge3 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (783620187 : Int) * (783620187 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (614060597473914969 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P00AtanDown ^ 2) = (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanDown) := pow_two q11EdgeS000G003082P00AtanDown
  have hBridge10 : (q11EdgeS000G003082P00AtanDown ^ 2) = N3.frac (614060597473914969) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87308425064614779994549529816709444794933464571227288713167003795333970473257687494945849 : Int) * (614060597473914969 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P00AtanP5 * (q11EdgeS000G003082P00AtanDown ^ 2)) = N3.frac (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P00AtanP5 * (q11EdgeS000G003082P00AtanDown ^ 2)) = q11EdgeS000G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P00AtanDown ^ 2) 5 q11EdgeS000G003082P00AtanP5 q11EdgeS000G003082P00AtanP6 q11EdgeS000G003082P00AtanP5_exact hBridge19
def q11EdgeS000G003082P00AtanSeries : QI := ⟨((104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Rat) / (715 * 2 ^ 494)), ((104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G003082P00AtanShifted : QI := ⟨((104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Rat) / (715 * 2 ^ 494)), ((104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS000G003082P00AtanPositive : QI := ⟨((1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Rat) / (13637542724609375 * 2 ^ 494)), ((1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS000G003082P00AtanValue : QI := ⟨((1723974353921 : Rat) / 1099511627776), ((1723974353923 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0ea9620248b96281 : q11EdgeS000G003082P00AtanSeries.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7201b90de140e2b : q11EdgeS000G003082P00AtanSeries.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanSeries_exact : atser q11EdgeS000G003082P00AtanRatio = q11EdgeS000G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P00AtanRatio q11EdgeS000G003082P00AtanDown q11EdgeS000G003082P00AtanUp q11EdgeS000G003082P00AtanH0 q11EdgeS000G003082P00AtanP6 q11EdgeS000G003082P00AtanSeries
    q11EdgeS000G003082P00AtanDown_exact q11EdgeS000G003082P00AtanUp_exact q11EdgeS000G003082P00AtanH0_exact q11EdgeS000G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00AtanDown = N3.frac (783620187) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G003082P00AtanUp = N3.frac (3134480749) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082P00AtanH0 = N3.frac (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_324efa4f3541d522
  have hBridge7 : q11EdgeS000G003082P00AtanP6 = N3.frac (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_957ded2eb61d5b31
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (783620187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783620187 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (783620187 : Int) * (135444029381926772628742531047584749832287436424205628676546719292681529932444189212058488520637172471227084476015331 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (106136675632298951987641703754361667561925299568486626069968102686367608217108012917416655429479054451054220056559930693086897 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) = N3.frac (106136675632298951987641703754361667561925299568486626069968102686367608217108012917416655429479054451054220056559930693086897) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (783620187 : Int) * (53612663659683884936412477483376662838365818041884282149234470933718634218677569079466714817790802685513681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) = N3.frac (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat)) = N3.frac (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((106136675632298951987641703754361667561925299568486626069968102686367608217108012917416655429479054451054220056559930693086897 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) - ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat))) = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((106136675632298951987641703754361667561925299568486626069968102686367608217108012917416655429479054451054220056559930693086897 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (42011965522569590274758028714656909924836173108389335010143878019926660751824715574757124925792899727302332896278347 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (104252986158708603721731224555654598289525804292855394625477411807889643379703207227098194139053450898107006379121727887262941030689628078053503901981 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) + ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat))) = N3.frac (104252986158708603721731224555654598289525804292855394625477411807889643379703207227098194139053450898107006379121727887262941030689628078053503901981) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3134480749 : Int) * 274877906944 - (783620187 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G003082P00AtanUp - q11EdgeS000G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((104252986158708603721731224555654598289525804292855394625477411807889643379703207227098194139053450898107006379121727887262941030689628078053503901981 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) + ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P00AtanUp - q11EdgeS000G003082P00AtanDown)) = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P00AtanSeries.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ea9620248b96281
  have hBridge52 : q11EdgeS000G003082P00AtanSeries.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7201b90de140e2b
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) - ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat))) = q11EdgeS000G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanH0) + ((q11EdgeS000G003082P00AtanDown * q11EdgeS000G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P00AtanUp - q11EdgeS000G003082P00AtanDown)) = q11EdgeS000G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4ee36ff3fe523769 : q11EdgeS000G003082P00AtanShifted.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6e0767e2e56e93b : q11EdgeS000G003082P00AtanShifted.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanShifted_exact : atanS q11EdgeS000G003082P00AtanReduced = q11EdgeS000G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P00AtanReduced q11EdgeS000G003082P00AtanRatio q11EdgeS000G003082P00AtanIndex q11EdgeS000G003082P00AtanSeries q11EdgeS000G003082P00AtanShifted
    q11EdgeS000G003082P00AtanIndex_exact q11EdgeS000G003082P00AtanRatio_exact q11EdgeS000G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00AtanSeries.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ea9620248b96281
  have hBridge5 : q11EdgeS000G003082P00AtanSeries.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c7201b90de140e2b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P00AtanSeries.lo) = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P00AtanSeries.hi) = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P00AtanShifted.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ee36ff3fe523769
  have hBridge17 : q11EdgeS000G003082P00AtanShifted.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6e0767e2e56e93b
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P00AtanSeries.lo) = q11EdgeS000G003082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P00AtanSeries.hi) = q11EdgeS000G003082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1fe322d9c50a2150 : q11EdgeS000G003082P00AtanPositive.lo = N3.frac (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e7302717f7e58ee : q11EdgeS000G003082P00AtanPositive.hi = N3.frac (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P00AtanPositive_exact : atanP q11EdgeS000G003082P00AtanMagnitude = q11EdgeS000G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P00AtanMagnitude q11EdgeS000G003082P00AtanReduced q11EdgeS000G003082P00AtanShifted q11EdgeS000G003082P00AtanPositive
    q11EdgeS000G003082P00AtanReduced_exact q11EdgeS000G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00AtanMagnitude = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (10781985580003029254271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10751248364153029254270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P00AtanShifted.lo = N3.frac (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ee36ff3fe523769
  have hBridge24 : q11EdgeS000G003082P00AtanShifted.hi = N3.frac (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f6e0767e2e56e93b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (104252986191968743745498195867191655738480891784878023290529086246370634894209261051167283110459953378768827139182220875965681332928171448578910560541 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P00AtanShifted.hi) = N3.frac (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (104252986158708603721731224555649976973318321637925171242318799547797911400661284400247078312471258965424305660408504603521103811719624821434913283811 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P00AtanShifted.lo) = N3.frac (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P00AtanPositive.lo = N3.frac (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fe322d9c50a2150
  have hBridge46 : q11EdgeS000G003082P00AtanPositive.hi = N3.frac (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e7302717f7e58ee
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P00AtanShifted.hi) = q11EdgeS000G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P00AtanShifted.lo) = q11EdgeS000G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P00AtanValue_exact : atanI q11EdgeS000G003082P00AtanArgument = q11EdgeS000G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P00AtanArgument q11EdgeS000G003082P00AtanMagnitude q11EdgeS000G003082P00AtanPositive q11EdgeS000G003082P00AtanValue
    q11EdgeS000G003082P00AtanMagnitude_exact q11EdgeS000G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00AtanArgument = N3.frac (10781985580003029254271) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (10781985580003029254271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781985580003029254271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P00AtanPositive.lo = N3.frac (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fe322d9c50a2150
  have hBridge10 : q11EdgeS000G003082P00AtanPositive.hi = N3.frac (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e7302717f7e58ee
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1723974353921 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77282884002763268183695460251519489341360761063793725614521019191934511305361100616822395747367455255481889854899497585610357697357036455801076120815634576127819776 rfl
  have hInt13 : (1093666618515002118807689715722806244678709115223480772352267872676872096089870044094833840413214190530604655539011899580701942138553396892880483054008030368386985751 : Int) * 1099511627776 < ((1723974353921 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 620232807708466246015630170780391107099341636437910765905571863974359486587180280128808499155881532050541940067539794717591299368483939792323135079184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P00AtanPositive.lo) = N3.frac (1723974353921) 1099511627776 := root129_rdn_cert (1723974353921 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1723974353923 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77282887837396336147375146754962185475755031807270850488704484253990349611550325797341800872797416307725006533706223101319170937772552460782313525495658191867871231 rfl
  have hInt17 : (1093666618515636505637192136621234021559649182292881216830141899471100831931975741829965393654591659824724055311508905401945130775188156270716223953410607136834638057 : Int) * 1099511627776 ≤ (1723974353923 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 620232803873833178051950484276948410964947365694433641031388398912303648280991054948289094030451570998298823388733069201882486128068423787341897674504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS000G003082P00AtanPositive.hi) = N3.frac (1723974353923) 1099511627776 := root129_rup_cert (1723974353923 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P00AtanValue.lo = N3.frac (1723974353921) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P00AtanValue.hi = N3.frac (1723974353923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1723974353921 : Int) * 1099511627776 = (1723974353921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P00AtanPositive.lo) = q11EdgeS000G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1723974353923 : Int) * 1099511627776 = (1723974353923 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P00AtanPositive.hi) = q11EdgeS000G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P00 : EV := ⟨⟨((-538433304209 : Rat) / 1099511627776), ((-269216652103 : Rat) / 549755813888)⟩, ⟨((844903970093 : Rat) / 1099511627776), ((422451985047 : Rat) / 549755813888)⟩, ⟨((1723974353921 : Rat) / 1099511627776), ((1723974353923 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P00AtU_exact : edge q11EdgeS000G003082P00U q11EdgeS000G003082Y = q11EdgeS000G003082P00 := by
  refine q11Edge082_exact q11EdgeS000G003082P00U q11EdgeS000G003082Y q11EdgeS000G003082P00LogArgument q11EdgeS000G003082P00AtanArgument q11EdgeS000G003082P00LogValue q11EdgeS000G003082P00AtanValue q11EdgeS000G003082P00
    q11EdgeS000G003082P00LogArgument_exact q11EdgeS000G003082P00AtanArgument_exact q11EdgeS000G003082P00LogValue_exact q11EdgeS000G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P00U = N3.frac (10781985580003029254271) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (10781985580003029254271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10781985580003029254271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P00LogValue.lo = N3.frac (844903970093) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G003082P00LogValue.hi = N3.frac (422451985047) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (844903970093 : Int) * (1099511627776 : Int) = (844903970093 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) = N3.frac (844903970093) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (422451985047 : Int) * (549755813888 : Int) = (422451985047 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) = N3.frac (422451985047) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P00AtanValue.lo = N3.frac (1723974353921) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P00AtanValue.hi = N3.frac (1723974353923) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((844903970093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254607657683 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-254607657683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10781985580003029254271 : Int) * (-254607657683 : Int) * (5497597756457066041043341803520000 : Int) = (-2745176093696453482474465533714093 : Int) * 5000036031976438645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2745176093696453482474465533714093) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1723974353921 : Int) * (8589996494464165689130221568 : Int) = (82797143494271985699765625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.lo) = N3.frac (82797143494271985699765625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497597756457066041043341803520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2745176093696453482474465533714093 : Int) * 8589996494464165689130221568 + (82797143494271985699765625 : Int) * 5497597756457066041043341803520000) * (5497597756457066041043341803520000 : Int) = (-2692185921860119411626615533714093 : Int) * 5497597756457066041043341803520000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.lo)) = N3.frac (-2692185921860119411626615533714093) (5497597756457066041043341803520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((422451985047 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127303828841 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-127303828841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10781985580003029254271 : Int) * (-127303828841 : Int) * (2748798878228533020521670901760000 : Int) = (-1372588046842835748447231252229911 : Int) * 5000036031976438645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1372588046842835748447231252229911) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1723974353923 : Int) * (8589996494464165689130221568 : Int) = (82797143494368039499296875 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.hi) = N3.frac (82797143494368039499296875) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748798878228533020521670901760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1372588046842835748447231252229911 : Int) * 8589996494464165689130221568 + (82797143494368039499296875 : Int) * 2748798878228533020521670901760000) * (2748798878228533020521670901760000 : Int) = (-1346092960924637975807456252229911 : Int) * 2748798878228533020521670901760000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.hi)) = N3.frac (-1346092960924637975807456252229911) (2748798878228533020521670901760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497597756457066041043341803520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-538433304209 : Int) * 5497597756457066041043341803520000 ≤ (-2692185921860119411626615533714093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112297669377511648941465594232832 rfl
  have hInt80 : (-2692185921860119411626615533714093 : Int) * 1099511627776 < ((-538433304209 : Int)+1) * 5497597756457066041043341803520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4385300087079554392101876209287167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.lo))) = N3.frac (-538433304209) 1099511627776 := root129_rdn_cert (-538433304209 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748798878228533020521670901760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-538433304206 : Int)-1) * 2748798878228533020521670901760000 < (-1346092960924637975807456252229911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019806262327470636064218298712063 rfl
  have hInt84 : (-1346092960924637975807456252229911 : Int) * 1099511627776 ≤ (-538433304206 : Int) * 2748798878228533020521670901760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1728992615901062384457452603047936 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.hi))) = N3.frac (-538433304206) 1099511627776 := root129_rup_cert (-538433304206 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P00.g.lo = N3.frac (-538433304209) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-538433304209 : Int) * 1099511627776 = (-538433304209 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.lo))) = q11EdgeS000G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P00.g.hi = N3.frac (-269216652103) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-538433304206 : Int) * 549755813888 = (-269216652103 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P00AtanValue.hi))) = q11EdgeS000G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P00.l.lo = N3.frac (844903970093) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844903970093 : Int) * 1099511627776 = (844903970093 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.lo) = q11EdgeS000G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P00.l.hi = N3.frac (422451985047) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (422451985047 : Int) * 549755813888 = (422451985047 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P00LogValue.hi) = q11EdgeS000G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P00.a.lo = N3.frac (1723974353921) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1723974353921 : Int) * 1099511627776 = (1723974353921 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P00AtanValue.lo = q11EdgeS000G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P00.a.hi = N3.frac (1723974353923) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1723974353923 : Int) * 1099511627776 = (1723974353923 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P00AtanValue.hi = q11EdgeS000G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P00_exact : edge (q11EdgeS000G003082X - pinnedEdge 0) q11EdgeS000G003082Y = q11EdgeS000G003082P00 := by
  rw [q11EdgeS000G003082P00U_exact]
  exact q11EdgeS000G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
