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
def q11EdgeS000G003082P08U : Rat := ((5781949548026590609271 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082P08LogArgument : Rat := ((33431885352363104917734213179517402991151441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082P08AtanArgument : Rat := ((5781949548026590609271 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082P08U_exact : q11EdgeS000G003082X - pinnedEdge 8 = q11EdgeS000G003082P08U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 32 - (40 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (5781949548026590609271 : Int) * 5000036031976438645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G003082X - pinnedEdge 8) = N3.frac (5781949548026590609271) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082P08U = N3.frac (5781949548026590609271) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5781949548026590609271 : Int) * 5000036031976438645000 = (5781949548026590609271 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X - pinnedEdge 8) = q11EdgeS000G003082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082P08LogArgument_exact : q11EdgeS000G003082P08U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082P08LogArgument := by
  have hBridge1 : q11EdgeS000G003082P08U = N3.frac (5781949548026590609271) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5781949548026590609271 : Int) * (5781949548026590609271 : Int) * (25000360321062689776075068417449436025000000 : Int) = (33430940575924895426511713179517402991151441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082P08U * q11EdgeS000G003082P08U) = N3.frac (33430940575924895426511713179517402991151441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08U ^ 2) = (q11EdgeS000G003082P08U * q11EdgeS000G003082P08U) := pow_two q11EdgeS000G003082P08U
  have hBridge8 : (q11EdgeS000G003082P08U ^ 2) = N3.frac (33430940575924895426511713179517402991151441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33430940575924895426511713179517402991151441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082P08U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082P08LogArgument = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 = (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082P08U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082P08AtanArgument_exact : q11EdgeS000G003082P08U / q11EdgeS000G003082Y = q11EdgeS000G003082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G003082P08U = N3.frac (5781949548026590609271) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5781949548026590609271 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (5781949548026590609271 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082P08U / q11EdgeS000G003082Y) = N3.frac (5781949548026590609271) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082P08AtanArgument = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5781949548026590609271 : Int) * 30737215850000000000 = (5781949548026590609271 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082P08U / q11EdgeS000G003082Y) = q11EdgeS000G003082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082P08LogK : Int := 1
def q11EdgeS000G003082P08LogDown : Rat := ((183791084465 : Rat) / 274877906944)
def q11EdgeS000G003082P08LogUp : Rat := ((735164337861 : Rat) / 1099511627776)
def q11EdgeS000G003082P08LogY : Rat := ((-91086822479 : Rat) / 458668991409)
theorem q11EdgeS000G003082P08LogK_exact : logRed q11EdgeS000G003082P08LogArgument = q11EdgeS000G003082P08LogK := by
  have hBridge1 : q11EdgeS000G003082P08LogArgument = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10625705921031681722821698384990964522501839 : Int) * 33431885352363104917734213179517402991151441 + (14209290489328312499424132670644260889163066 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082P08LogArgument.num = (33431885352363104917734213179517402991151441 : Int) ∧ q11EdgeS000G003082P08LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-10625705921031681722821698384990964522501839) (14209290489328312499424132670644260889163066) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33431885352363104917734213179517402991151441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33431885352363104917734213179517402991151441 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33431885352363104917734213179517402991151441 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33431885352363104917734213179517402991151441 : Int) * 1 * (25000360321062689776075068417449436025000000 : Int) = (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082P08LogArgument / pow2z (0 : Int)) = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt41 : (4 : Int) * 25000360321062689776075068417449436025000000 < (33431885352363104917734213179517402991151441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294214772838555648902365868754464873454322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G003082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33431885352363104917734213179517402991151441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G003082P08LogDown_exact : rdn (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK) = q11EdgeS000G003082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogArgument = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33431885352363104917734213179517402991151441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK) = N3.frac (33431885352363104917734213179517402991151441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000720642125379552150136834898872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735164337860 : Int) * 50000720642125379552150136834898872050000000 ≤ (33431885352363104917734213179517402991151441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6430134745776617200946854221981405438025216 rfl
  have hInt18 : (33431885352363104917734213179517402991151441 : Int) * 1099511627776 < ((735164337860 : Int)+1) * 50000720642125379552150136834898872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43570585896348762351203282612917466611974783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK)) = N3.frac (735164337860) 1099511627776 := root129_rdn_cert (735164337860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P08LogDown = N3.frac (183791084465) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735164337860 : Int) * 274877906944 = (183791084465 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK)) = q11EdgeS000G003082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P08LogUp_exact : rup (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK) = q11EdgeS000G003082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G003082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G003082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogArgument = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50000720642125379552150136834898872050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33431885352363104917734213179517402991151441 : Int) * 1 * (50000720642125379552150136834898872050000000 : Int) = (33431885352363104917734213179517402991151441 : Int) * 25000360321062689776075068417449436025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK) = N3.frac (33431885352363104917734213179517402991151441) (50000720642125379552150136834898872050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50000720642125379552150136834898872050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735164337861 : Int)-1) * 50000720642125379552150136834898872050000000 < (33431885352363104917734213179517402991151441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6430134745776617200946854221981405438025215 rfl
  have hInt18 : (33431885352363104917734213179517402991151441 : Int) * 1099511627776 ≤ (735164337861 : Int) * 50000720642125379552150136834898872050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43570585896348762351203282612917466611974784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK)) = N3.frac (735164337861) 1099511627776 := root129_rup_cert (735164337861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082P08LogUp = N3.frac (735164337861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735164337861 : Int) * 1099511627776 = (735164337861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082P08LogArgument / pow2z q11EdgeS000G003082P08LogK)) = q11EdgeS000G003082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082P08LogY_exact : logCoordinate q11EdgeS000G003082P08LogDown = q11EdgeS000G003082P08LogY := by
  have hBridge1 : q11EdgeS000G003082P08LogDown = N3.frac (183791084465) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183791084465 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91086822479 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082P08LogDown - (1 : Rat)) = N3.frac (-91086822479) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183791084465 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458668991409 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082P08LogDown + (1 : Rat)) = N3.frac (458668991409) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91086822479 : Int) * 274877906944 * (458668991409 : Int) = (-91086822479 : Int) * 274877906944 * (458668991409 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082P08LogDown - (1 : Rat)) / (q11EdgeS000G003082P08LogDown + (1 : Rat))) = N3.frac (-91086822479) (458668991409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082P08LogDown = ((q11EdgeS000G003082P08LogDown - (1 : Rat)) / (q11EdgeS000G003082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082P08LogDown = N3.frac (-91086822479) (458668991409) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt23 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91086822479 : Int) * 458668991409 = (-91086822479 : Int) * 458668991409 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082P08LogDown = q11EdgeS000G003082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082P08LogH0 : Rat := ((17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028 : Rat) / 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265)
def q11EdgeS000G003082P08LogH1 : Rat := ((28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843 : Rat) / 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065)
def q11EdgeS000G003082P08LogH2 : Rat := ((81975854457928017441905558351822161578016597202802725729181138755593568 : Rat) / 398303848234202621808668901126111360189724120105792417451553426022907865)
def q11EdgeS000G003082P08LogH3 : Rat := ((55806629924814981809560007936894400384664922239 : Rat) / 378656779855687027031993853042639526326675183333)
def q11EdgeS000G003082P08LogH4 : Rat := ((29491616833895434706260 : Rat) / 257127742275738052650899)
def q11EdgeS000G003082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P08LogP1 : Rat := ((8296809229320859705441 : Rat) / 210377243680149315805281)
def q11EdgeS000G003082P08LogP2 : Rat := ((68837043387743797971737171580553685285004481 : Rat) / 44258584658456925237505775030957866713507488961)
def q11EdgeS000G003082P08LogP3 : Rat := ((571127816898593201964241258098680535118993605131388702908025081121 : Rat) / 9310999049630710639683169117233772056383161249226316252114235933003041)
def q11EdgeS000G003082P08LogP4 : Rat := ((4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361 : Rat) / 1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521)
def q11EdgeS000G003082P08LogP5 : Rat := ((39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201 : Rat) / 412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401)
def q11EdgeS000G003082P08LogP6 : Rat := ((326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641 : Rat) / 86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681)
theorem q11EdgeS000G003082P08LogH6_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 6 0 = q11EdgeS000G003082P08LogH6 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082P08LogH5_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 5 1 = q11EdgeS000G003082P08LogH5 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210377243680149315805281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH6)) = q11EdgeS000G003082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 5 0 q11EdgeS000G003082P08LogH6 q11EdgeS000G003082P08LogH5 q11EdgeS000G003082P08LogH6_exact hBridge32
theorem q11EdgeS000G003082P08LogH4_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 4 2 = q11EdgeS000G003082P08LogH4 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH4 = N3.frac (29491616833895434706260) (257127742275738052650899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2314149680481642473858091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (1 : Int) * (2314149680481642473858091 : Int) = (8296809229320859705441 : Int) * 210377243680149315805281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH5) = N3.frac (8296809229320859705441) (2314149680481642473858091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2314149680481642473858091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257127742275738052650899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2314149680481642473858091 + (8296809229320859705441 : Int) * 9) * (257127742275738052650899 : Int) = (29491616833895434706260 : Int) * 9 * 2314149680481642473858091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH5)) = N3.frac (29491616833895434706260) (257127742275738052650899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257127742275738052650899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257127742275738052650899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29491616833895434706260 : Int) * 257127742275738052650899 = (29491616833895434706260 : Int) * 257127742275738052650899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH5)) = q11EdgeS000G003082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 4 1 q11EdgeS000G003082P08LogH5 q11EdgeS000G003082P08LogH4 q11EdgeS000G003082P08LogH5_exact hBridge32
theorem q11EdgeS000G003082P08LogH3_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 3 3 = q11EdgeS000G003082P08LogH3 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH3 = N3.frac (55806629924814981809560007936894400384664922239) (378656779855687027031993853042639526326675183333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH4 = N3.frac (29491616833895434706260) (257127742275738052650899) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257127742275738052650899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54093825693669575290284836148948503760953597619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (29491616833895434706260 : Int) * (54093825693669575290284836148948503760953597619 : Int) = (244686318735058074182167398277985231958760660 : Int) * 210377243680149315805281 * 257127742275738052650899 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH4) = N3.frac (244686318735058074182167398277985231958760660) (54093825693669575290284836148948503760953597619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54093825693669575290284836148948503760953597619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378656779855687027031993853042639526326675183333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54093825693669575290284836148948503760953597619 + (244686318735058074182167398277985231958760660 : Int) * 7) * (378656779855687027031993853042639526326675183333 : Int) = (55806629924814981809560007936894400384664922239 : Int) * 7 * 54093825693669575290284836148948503760953597619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH4)) = N3.frac (55806629924814981809560007936894400384664922239) (378656779855687027031993853042639526326675183333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378656779855687027031993853042639526326675183333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378656779855687027031993853042639526326675183333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55806629924814981809560007936894400384664922239 : Int) * 378656779855687027031993853042639526326675183333 = (55806629924814981809560007936894400384664922239 : Int) * 378656779855687027031993853042639526326675183333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH4)) = q11EdgeS000G003082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 3 2 q11EdgeS000G003082P08LogH4 q11EdgeS000G003082P08LogH3 q11EdgeS000G003082P08LogH4_exact hBridge32
theorem q11EdgeS000G003082P08LogH2_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 2 4 = q11EdgeS000G003082P08LogH2 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH2 = N3.frac (81975854457928017441905558351822161578016597202802725729181138755593568) (398303848234202621808668901126111360189724120105792417451553426022907865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH3 = N3.frac (55806629924814981809560007936894400384664922239) (378656779855687027031993853042639526326675183333) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378656779855687027031993853042639526326675183333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79660769646840524361733780225222272037944824021158483490310685204581573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (55806629924814981809560007936894400384664922239 : Int) * (79660769646840524361733780225222272037944824021158483490310685204581573 : Int) = (463016962217498616034355625319977908014354636328848447774090710202399 : Int) * 210377243680149315805281 * 378656779855687027031993853042639526326675183333 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH3) = N3.frac (463016962217498616034355625319977908014354636328848447774090710202399) (79660769646840524361733780225222272037944824021158483490310685204581573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79660769646840524361733780225222272037944824021158483490310685204581573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (398303848234202621808668901126111360189724120105792417451553426022907865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79660769646840524361733780225222272037944824021158483490310685204581573 + (463016962217498616034355625319977908014354636328848447774090710202399 : Int) * 5) * (398303848234202621808668901126111360189724120105792417451553426022907865 : Int) = (81975854457928017441905558351822161578016597202802725729181138755593568 : Int) * 5 * 79660769646840524361733780225222272037944824021158483490310685204581573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH3)) = N3.frac (81975854457928017441905558351822161578016597202802725729181138755593568) (398303848234202621808668901126111360189724120105792417451553426022907865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (398303848234202621808668901126111360189724120105792417451553426022907865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (398303848234202621808668901126111360189724120105792417451553426022907865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81975854457928017441905558351822161578016597202802725729181138755593568 : Int) * 398303848234202621808668901126111360189724120105792417451553426022907865 = (81975854457928017441905558351822161578016597202802725729181138755593568 : Int) * 398303848234202621808668901126111360189724120105792417451553426022907865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH3)) = q11EdgeS000G003082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 2 3 q11EdgeS000G003082P08LogH3 q11EdgeS000G003082P08LogH2 q11EdgeS000G003082P08LogH3_exact hBridge32
theorem q11EdgeS000G003082P08LogH1_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 1 5 = q11EdgeS000G003082P08LogH1 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH1 = N3.frac (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843) (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH2 = N3.frac (81975854457928017441905558351822161578016597202802725729181138755593568) (398303848234202621808668901126111360189724120105792417451553426022907865) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398303848234202621808668901126111360189724120105792417451553426022907865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (81975854457928017441905558351822161578016597202802725729181138755593568 : Int) * (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) = (680138025848000715844320078283387066929723603396927552615726253757235262474691773519594203488 : Int) * 210377243680149315805281 * 398303848234202621808668901126111360189724120105792417451553426022907865 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH2) = N3.frac (680138025848000715844320078283387066929723603396927552615726253757235262474691773519594203488) (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 + (680138025848000715844320078283387066929723603396927552615726253757235262474691773519594203488 : Int) * 3) * (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) = (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843 : Int) * 3 * 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH2)) = N3.frac (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843) (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843 : Int) * 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 = (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843 : Int) * 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH2)) = q11EdgeS000G003082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 1 4 q11EdgeS000G003082P08LogH2 q11EdgeS000G003082P08LogH1 q11EdgeS000G003082P08LogH2_exact hBridge32
theorem q11EdgeS000G003082P08LogH0_exact : hsum (q11EdgeS000G003082P08LogY ^ 2) 0 6 = q11EdgeS000G003082P08LogH0 := by
  have hBridge1 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt2 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge6 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge8 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082P08LogH0 = N3.frac (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028) (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082P08LogH1 = N3.frac (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843) (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065) := rfl
  have hInt19 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8296809229320859705441 : Int) * (28611493272084019295371930385952733374639119914381157448494581339985416460776207823191508681843 : Int) * (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) = (237384101444478374656763940713034568178658516124810794857775749936806804514808893371917676238318854413235539165007763 : Int) * 210377243680149315805281 * 83794065738708055738582830923008038923128188932952689687636565258684543594904548149015743435065 := rfl
  have hBridge23 : ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH1) = N3.frac (237384101444478374656763940713034568178658516124810794857775749936806804514808893371917676238318854413235539165007763) (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 + (237384101444478374656763940713034568178658516124810794857775749936806804514808893371917676238318854413235539165007763 : Int) * 1) * (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) = (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028 : Int) * 1 * 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH1)) = N3.frac (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028) (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028 : Int) * 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 = (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028 : Int) * 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082P08LogY ^ 2) * q11EdgeS000G003082P08LogH1)) = q11EdgeS000G003082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 0 5 q11EdgeS000G003082P08LogH1 q11EdgeS000G003082P08LogH0 q11EdgeS000G003082P08LogH1_exact hBridge32
theorem q11EdgeS000G003082P08LogP0_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P08LogP0 := by
  have hBridge1 : q11EdgeS000G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082P08LogP1_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P08LogP1 := by
  have hBridge1 : q11EdgeS000G003082P08LogP1 = N3.frac (8296809229320859705441) (210377243680149315805281) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8296809229320859705441 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 1 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP0 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8296809229320859705441 : Int) * 210377243680149315805281 = (8296809229320859705441 : Int) * 210377243680149315805281 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP0 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 0 q11EdgeS000G003082P08LogP0 q11EdgeS000G003082P08LogP1 q11EdgeS000G003082P08LogP0_exact hBridge19
theorem q11EdgeS000G003082P08LogP2_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P08LogP2 := by
  have hBridge1 : q11EdgeS000G003082P08LogP2 = N3.frac (68837043387743797971737171580553685285004481) (44258584658456925237505775030957866713507488961) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP1 = N3.frac (8296809229320859705441) (210377243680149315805281) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44258584658456925237505775030957866713507488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8296809229320859705441 : Int) * (8296809229320859705441 : Int) * (44258584658456925237505775030957866713507488961 : Int) = (68837043387743797971737171580553685285004481 : Int) * 210377243680149315805281 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP1 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (68837043387743797971737171580553685285004481) (44258584658456925237505775030957866713507488961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44258584658456925237505775030957866713507488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44258584658456925237505775030957866713507488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68837043387743797971737171580553685285004481 : Int) * 44258584658456925237505775030957866713507488961 = (68837043387743797971737171580553685285004481 : Int) * 44258584658456925237505775030957866713507488961 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP1 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 1 q11EdgeS000G003082P08LogP1 q11EdgeS000G003082P08LogP2 q11EdgeS000G003082P08LogP1_exact hBridge19
theorem q11EdgeS000G003082P08LogP3_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P08LogP3 := by
  have hBridge1 : q11EdgeS000G003082P08LogP3 = N3.frac (571127816898593201964241258098680535118993605131388702908025081121) (9310999049630710639683169117233772056383161249226316252114235933003041) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP2 = N3.frac (68837043387743797971737171580553685285004481) (44258584658456925237505775030957866713507488961) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (44258584658456925237505775030957866713507488961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9310999049630710639683169117233772056383161249226316252114235933003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68837043387743797971737171580553685285004481 : Int) * (8296809229320859705441 : Int) * (9310999049630710639683169117233772056383161249226316252114235933003041 : Int) = (571127816898593201964241258098680535118993605131388702908025081121 : Int) * 44258584658456925237505775030957866713507488961 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP2 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (571127816898593201964241258098680535118993605131388702908025081121) (9310999049630710639683169117233772056383161249226316252114235933003041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9310999049630710639683169117233772056383161249226316252114235933003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9310999049630710639683169117233772056383161249226316252114235933003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571127816898593201964241258098680535118993605131388702908025081121 : Int) * 9310999049630710639683169117233772056383161249226316252114235933003041 = (571127816898593201964241258098680535118993605131388702908025081121 : Int) * 9310999049630710639683169117233772056383161249226316252114235933003041 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP2 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 2 q11EdgeS000G003082P08LogP2 q11EdgeS000G003082P08LogP3 q11EdgeS000G003082P08LogP2_exact hBridge19
theorem q11EdgeS000G003082P08LogP4_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P08LogP4 := by
  have hBridge1 : q11EdgeS000G003082P08LogP4 = N3.frac (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361) (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP3 = N3.frac (571127816898593201964241258098680535118993605131388702908025081121) (9310999049630710639683169117233772056383161249226316252114235933003041) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (9310999049630710639683169117233772056383161249226316252114235933003041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571127816898593201964241258098680535118993605131388702908025081121 : Int) * (8296809229320859705441 : Int) * (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 : Int) = (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361 : Int) * 9310999049630710639683169117233772056383161249226316252114235933003041 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP3 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361) (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361 : Int) * 1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 = (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361 : Int) * 1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP3 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 3 q11EdgeS000G003082P08LogP3 q11EdgeS000G003082P08LogP4 q11EdgeS000G003082P08LogP3_exact hBridge19
theorem q11EdgeS000G003082P08LogP5_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P08LogP5 := by
  have hBridge1 : q11EdgeS000G003082P08LogP5 = N3.frac (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201) (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP4 = N3.frac (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361) (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4738538542366122138272821795125235129186526648455128091900461676526530453352524190079361 : Int) * (8296809229320859705441 : Int) * (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 : Int) = (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201 : Int) * 1958822315969798705577260982615772338462736884146945992697997629423794525595171255431536859521 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP4 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201) (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201 : Int) * 412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 = (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201 : Int) * 412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP4 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 4 q11EdgeS000G003082P08LogP4 q11EdgeS000G003082P08LogP5 q11EdgeS000G003082P08LogP4_exact hBridge19
theorem q11EdgeS000G003082P08LogP6_exact : (q11EdgeS000G003082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P08LogP6 := by
  have hBridge1 : q11EdgeS000G003082P08LogP6 = N3.frac (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641) (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681) := rfl
  have hBridge2 : q11EdgeS000G003082P08LogP5 = N3.frac (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201) (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401) := rfl
  have hBridge3 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hInt4 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge8 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge10 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge9.trans hBridge8
  have hInt11 : (412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39314750311795855734687581438131044704309549352613599867626119944439237040146988275980599689785359864873503201 : Int) * (8296809229320859705441 : Int) * (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 : Int) = (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641 : Int) * 412091639692892780935287432726913321209760209464435314081093769976988476363258983134863875814161208748622811886930401 * 210377243680149315805281 := rfl
  have hBridge15 : (q11EdgeS000G003082P08LogP5 * (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641) (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641 : Int) * 86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 = (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641 : Int) * 86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 := rfl
  have hBridge19 : (q11EdgeS000G003082P08LogP5 * (q11EdgeS000G003082P08LogY ^ 2)) = q11EdgeS000G003082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08LogY ^ 2) 5 q11EdgeS000G003082P08LogP5 q11EdgeS000G003082P08LogP6 q11EdgeS000G003082P08LogP5_exact hBridge19
def q11EdgeS000G003082P08LogPositive : QI := ⟨((319539911833 : Rat) / 1099511627776), ((319539915257 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P08LogPositive_exact : logPos q11EdgeS000G003082P08LogArgument q11EdgeS000G003082P08LogK = q11EdgeS000G003082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082P08LogArgument q11EdgeS000G003082P08LogK q11EdgeS000G003082P08LogDown q11EdgeS000G003082P08LogUp q11EdgeS000G003082P08LogY q11EdgeS000G003082P08LogH0 q11EdgeS000G003082P08LogP6 q11EdgeS000G003082P08LogPositive
    q11EdgeS000G003082P08LogDown_exact q11EdgeS000G003082P08LogUp_exact q11EdgeS000G003082P08LogY_exact q11EdgeS000G003082P08LogH0_exact q11EdgeS000G003082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08LogDown = N3.frac (183791084465) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G003082P08LogUp = N3.frac (735164337861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082P08LogY = N3.frac (-91086822479) (458668991409) := rfl
  have hBridge7 : q11EdgeS000G003082P08LogH0 = N3.frac (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028) (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265) := rfl
  have hBridge8 : q11EdgeS000G003082P08LogP6 = N3.frac (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641) (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183791084465 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183791084464 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458668991409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458668991408 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91086822479 : Int) * 1 < (0 : Int) * 458668991409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91086822478 rfl
  have hBridge16 : q11EdgeS000G003082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082P08LogY) = N3.frac (91086822479) (458668991409) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91086822479) (458668991409))
  have hInt18 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91086822479 : Int) * (17865748688307114003555170785142104419929511920992321452771231465619091626720887616363316808288548339770989158772586028 : Int) * (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) = (-1627334279226257196274644816188765916086600722040541857690676543107065190836360823192994893684215878433330265019352089064191723412 : Int) * 458668991409 * 17628364586862635628898406844429069851750853404867510657913455715682284822206078722991399132050229485357753619607578265 := rfl
  have hBridge22 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0) = N3.frac (-1627334279226257196274644816188765916086600722040541857690676543107065190836360823192994893684215878433330265019352089064191723412) (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1627334279226257196274644816188765916086600722040541857690676543107065190836360823192994893684215878433330265019352089064191723412 : Int) * (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) = (-3254668558452514392549289632377531832173201444081083715381353086214130381672721646385989787368431756866660530038704178128383446824 : Int) * 1 * 8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) = N3.frac (-3254668558452514392549289632377531832173201444081083715381353086214130381672721646385989787368431756866660530038704178128383446824) (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39764172124133582288565157019415816567272123658706141625027918539653149577643162873221175459124310055991484170178780014120377444775864778863266096172529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91086822479 : Int) * (326186983235353002628037782286331132240526471310977855601196622173501582541700684727334977880740126387863740818375337828798630616641 : Int) * (39764172124133582288565157019415816567272123658706141625027918539653149577643162873221175459124310055991484170178780014120377444775864778863266096172529 : Int) = (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 458668991409 * 86694703302223996733966134534749194637750654157185271926828692724030725359226641509099705155133390405155877421131410535833739271944515247681 := rfl
  have hBridge32 : ((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) = N3.frac (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039) (39764172124133582288565157019415816567272123658706141625027918539653149577643162873221175459124310055991484170178780014120377444775864778863266096172529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458668991409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91086822479 : Int) * (-91086822479 : Int) * (210377243680149315805281 : Int) = (8296809229320859705441 : Int) * 458668991409 * 458668991409 := rfl
  have hBridge37 : (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) = N3.frac (8296809229320859705441) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082P08LogY ^ 2) = (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogY) := pow_two q11EdgeS000G003082P08LogY
  have hBridge39 : (q11EdgeS000G003082P08LogY ^ 2) = N3.frac (8296809229320859705441) (210377243680149315805281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210377243680149315805281 - (8296809229320859705441 : Int) * 1) * (210377243680149315805281 : Int) = (202080434450828456099840 : Int) * 1 * 210377243680149315805281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2)) = N3.frac (202080434450828456099840) (210377243680149315805281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39764172124133582288565157019415816567272123658706141625027918539653149577643162873221175459124310055991484170178780014120377444775864778863266096172529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210377243680149315805281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (38195961872375517230438230022513792036243018379183335224862447965490939540077419448782921054166698753837704257804451240559518036453365047380144616898560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (202080434450828456099840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 210377243680149315805281 * (38195961872375517230438230022513792036243018379183335224862447965490939540077419448782921054166698753837704257804451240559518036453365047380144616898560 : Int) = (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 39764172124133582288565157019415816567272123658706141625027918539653149577643162873221175459124310055991484170178780014120377444775864778863266096172529 * (202080434450828456099840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))) = N3.frac (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039) (38195961872375517230438230022513792036243018379183335224862447965490939540077419448782921054166698753837704257804451240559518036453365047380144616898560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38195961872375517230438230022513792036243018379183335224862447965490939540077419448782921054166698753837704257804451240559518036453365047380144616898560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * (19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 : Int) = (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 1 * 38195961872375517230438230022513792036243018379183335224862447965490939540077419448782921054166698753837704257804451240559518036453365047380144616898560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2)))) = N3.frac (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039) (19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G003082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G003082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G003082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735164337861 : Int) * 274877906944 - (183791084465 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735164337860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183791084465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (735164337860 : Int) = (1 : Int) * 1099511627776 * (183791084465 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) / q11EdgeS000G003082P08LogDown) = N3.frac (1) (735164337860) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3254668558452514392549289632377531832173201444081083715381353086214130381672721646385989787368431756866660530038704178128383446824 : Int) * 19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 - (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385) * (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) = (-591934354944754969788075561480839484905192249064361327396588772555273156967788713952140233101028912108185866708786952134814526660502361664016870778441347 : Int) * 8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 * 19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) = N3.frac (-591934354944754969788075561480839484905192249064361327396588772555273156967788713952140233101028912108185866708786952134814526660502361664016870778441347) (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-591934354944754969788075561480839484905192249064361327396588772555273156967788713952140233101028912108185866708786952134814526660502361664016870778441347 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560) * (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Int) = (40757125984079076338897761121796844097346901074086319825294347855365280351817043141129420838287834060612513011024751920586674859944917179896923766165556085825198896877 : Int) * 1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogK : Rat) * L2.lo)) = N3.frac (40757125984079076338897761121796844097346901074086319825294347855365280351817043141129420838287834060612513011024751920586674859944917179896923766165556085825198896877) (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3254668558452514392549289632377531832173201444081083715381353086214130381672721646385989787368431756866660530038704178128383446824 : Int) * 19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 + (29711335836919148027279697943219894590603908221803326337046292543892173786801455884511507648990367525423368059964220578003434160816273070273039 : Int) * 8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385) * (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) = (-591934350369209250902526765279766001649328482111359461238876516650144105208393950784716026886256734163669267793588270900324557647973500898310817956393341 : Int) * 8085584205246418055534300681061223839342573083965594644737722757521779843689931014223319739279236764376033986243326969180580125385 * 19097980936187758615219115011256896018121509189591667612431223982745469770038709724391460527083349376918852128902225620279759018226682523690072308449280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) = N3.frac (-591934350369209250902526765279766001649328482111359461238876516650144105208393950784716026886256734163669267793588270900324557647973500898310817956393341) (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735164337860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-591934350369209250902526765279766001649328482111359461238876516650144105208393950784716026886256734163669267793588270900324557647973500898310817956393341 : Int) * 735164337860 + (1 : Int) * 1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560) * (294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912 : Int) = (-118386870073441791457208984858158674123040101098529931049919176841843129752501652439276335347126204532462749409426744337691924100375130868927411092487449 : Int) * 1470544532086457413371871855866780993395356207598558406157204246671401172292980648778142460585417902022751613925471372761541444403454554324135567750594560 * 735164337860 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) / q11EdgeS000G003082P08LogDown)) = N3.frac (-118386870073441791457208984858158674123040101098529931049919176841843129752501652439276335347126204532462749409426744337691924100375130868927411092487449) (294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-118386870073441791457208984858158674123040101098529931049919176841843129752501652439276335347126204532462749409426744337691924100375130868927411092487449 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912) * (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Int) = (40757126420627882768140961588156227842861161883753759585539503624108420249300645283695144022653189561277249007484583954542979197689837785760624323913163942034394564883 : Int) * 294108906417291482674374371173356198679071241519711681231440849334280234458596129755628492117083580404550322785094274552308288880690910864827113550118912 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) / q11EdgeS000G003082P08LogDown)) + ((q11EdgeS000G003082P08LogK : Rat) * L2.hi)) = N3.frac (40757126420627882768140961588156227842861161883753759585539503624108420249300645283695144022653189561277249007484583954542979197689837785760624323913163942034394564883) (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319539911833 : Int) * 140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 ≤ (40757125984079076338897761121796844097346901074086319825294347855365280351817043141129420838287834060612513011024751920586674859944917179896923766165556085825198896877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71128140684619206737016627113596281171772043653876294269910208522674915754248393712872784260916206152317090503559129962315654677713020663638144581887599304189832855552 rfl
  have hInt115 : (40757125984079076338897761121796844097346901074086319825294347855365280351817043141129420838287834060612513011024751920586674859944917179896923766165556085825198896877 : Int) * 1099511627776 < ((319539911833 : Int)+1) * 140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69113914453630897535050619882976308072627619088600970721583421569125885741587926094002679280631369037535777950942152993001026650436255528467679674112400695810167144447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogK : Rat) * L2.lo))) = N3.frac (319539911833) 1099511627776 := root129_rdn_cert (319539911833 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319539915257 : Int)-1) * 140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 < (40757126420627882768140961588156227842861161883753759585539503624108420249300645283695144022653189561277249007484583954542979197689837785760624323913163942034394564883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13062163141637795997518508488243938650576884167772620496660774604016553546925210282335261580365656794799663800512661564482800851822145725513118444586077013154576990207 rfl
  have hInt119 : (40757126420627882768140961588156227842861161883753759585539503624108420249300645283695144022653189561277249007484583954542979197689837785760624323913163942034394564883 : Int) * 1099511627776 ≤ (319539915257 : Int) * 140242055138250104272067246996572589244399662742477264991493630091800801495836319806875463541547575189852868454501282955316681328149276192105824256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127179891996612308274548738508328650593822778574704644494832855487784247948911109524540201961181918395053204653988621390833880476327130466592705811413922986845423009792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) / q11EdgeS000G003082P08LogDown)) + ((q11EdgeS000G003082P08LogK : Rat) * L2.hi))) = N3.frac (319539915257) 1099511627776 := root129_rup_cert (319539915257 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082P08LogPositive.lo = N3.frac (319539911833) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082P08LogPositive.hi = N3.frac (319539915257) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319539911833 : Int) * 1099511627776 = (319539911833 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogK : Rat) * L2.lo))) = q11EdgeS000G003082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319539915257 : Int) * 1099511627776 = (319539915257 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082P08LogY * q11EdgeS000G003082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082P08LogY) * q11EdgeS000G003082P08LogP6) / ((1 : Rat) - (q11EdgeS000G003082P08LogY ^ 2))))) + ((q11EdgeS000G003082P08LogUp - q11EdgeS000G003082P08LogDown) / q11EdgeS000G003082P08LogDown)) + ((q11EdgeS000G003082P08LogK : Rat) * L2.hi))) = q11EdgeS000G003082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082P08LogValue : QI := ⟨((319539911833 : Rat) / 1099511627776), ((319539915257 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082P08LogValue_exact : logI q11EdgeS000G003082P08LogArgument = q11EdgeS000G003082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082P08LogArgument q11EdgeS000G003082P08LogK q11EdgeS000G003082P08LogPositive q11EdgeS000G003082P08LogValue q11EdgeS000G003082P08LogK_exact q11EdgeS000G003082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08LogArgument = N3.frac (33431885352363104917734213179517402991151441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (33431885352363104917734213179517402991151441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33431885352363104917734213179517402991151440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P08LogPositive.lo = N3.frac (319539911833) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082P08LogPositive.hi = N3.frac (319539915257) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082P08LogValue.lo = N3.frac (319539911833) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082P08LogValue.hi = N3.frac (319539915257) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319539911833 : Int) * 1099511627776 = (319539911833 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082P08LogPositive.lo = q11EdgeS000G003082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319539915257 : Int) * 1099511627776 = (319539915257 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082P08LogPositive.hi = q11EdgeS000G003082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082P08AtanMagnitude : Rat := ((5781949548026590609271 : Rat) / 30737215850000000000)
def q11EdgeS000G003082P08AtanReduced : Rat := ((30737215850000000000 : Rat) / 5781949548026590609271)
def q11EdgeS000G003082P08AtanRatio : Rat := ((30737215850000000000 : Rat) / 5781949548026590609271)
def q11EdgeS000G003082P08AtanDown : Rat := ((5845074563 : Rat) / 1099511627776)
def q11EdgeS000G003082P08AtanUp : Rat := ((1461268641 : Rat) / 274877906944)
def q11EdgeS000G003082P08AtanIndex : Nat := 0
theorem q11EdgeS000G003082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082P08AtanArgument = q11EdgeS000G003082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082P08AtanArgument = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (5781949548026590609271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781949548026590609271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082P08AtanMagnitude = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781949548026590609271 : Int) * 30737215850000000000 = (5781949548026590609271 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082P08AtanArgument = q11EdgeS000G003082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082P08AtanMagnitude = q11EdgeS000G003082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G003082P08AtanMagnitude = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (5781949548026590609271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5751212332176590609270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (5781949548026590609271 : Int) = (30737215850000000000 : Int) * 1 * (5781949548026590609271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082P08AtanMagnitude) = N3.frac (30737215850000000000) (5781949548026590609271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082P08AtanReduced = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hInt14 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 5781949548026590609271 = (30737215850000000000 : Int) * 5781949548026590609271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082P08AtanMagnitude) = q11EdgeS000G003082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082P08AtanIndex_exact : atIdx q11EdgeS000G003082P08AtanReduced = q11EdgeS000G003082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G003082P08AtanReduced = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5781949548026590609271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5781949548026590609270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 5781949548026590609271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5536051821226590609270 rfl
  have hBridge13 : q11EdgeS000G003082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082P08AtanIndex]
theorem q11EdgeS000G003082P08AtanRatio_exact : (q11EdgeS000G003082P08AtanReduced - (q11EdgeS000G003082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082P08AtanReduced * ((q11EdgeS000G003082P08AtanIndex : Rat) / 4)) = q11EdgeS000G003082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G003082P08AtanReduced = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 5781949548026590609271) * (5781949548026590609271 : Int) = (30737215850000000000 : Int) * 5781949548026590609271 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082P08AtanReduced - ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (5781949548026590609271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5781949548026590609271 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082P08AtanReduced * ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082P08AtanReduced * ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (5781949548026590609271 : Int) = (30737215850000000000 : Int) * 5781949548026590609271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P08AtanReduced - ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P08AtanReduced * ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (5781949548026590609271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082P08AtanRatio = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hInt35 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5781949548026590609271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 5781949548026590609271 = (30737215850000000000 : Int) * 5781949548026590609271 := rfl
  have hBridge38 : ((q11EdgeS000G003082P08AtanReduced - ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082P08AtanReduced * ((q11EdgeS000G003082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082P08AtanDown_exact : rdn q11EdgeS000G003082P08AtanRatio = q11EdgeS000G003082P08AtanDown := by
  have hBridge1 : q11EdgeS000G003082P08AtanRatio = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hInt2 : 0 < (5781949548026590609271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5845074563 : Int) * 5781949548026590609271 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4816195831735405926427 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((5845074563 : Int)+1) * 5781949548026590609271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965753716291184682843 rfl
  have hBridge5 : (rdn q11EdgeS000G003082P08AtanRatio) = N3.frac (5845074563) 1099511627776 := root129_rdn_cert (5845074563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5845074563 : Int) * 1099511627776 = (5845074563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082P08AtanRatio) = q11EdgeS000G003082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082P08AtanUp_exact : rup q11EdgeS000G003082P08AtanRatio = q11EdgeS000G003082P08AtanUp := by
  have hBridge1 : q11EdgeS000G003082P08AtanRatio = N3.frac (30737215850000000000) (5781949548026590609271) := rfl
  have hInt2 : 0 < (5781949548026590609271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5845074564 : Int)-1) * 5781949548026590609271 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4816195831735405926426 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (5845074564 : Int) * 5781949548026590609271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965753716291184682844 rfl
  have hBridge5 : (rup q11EdgeS000G003082P08AtanRatio) = N3.frac (5845074564) 1099511627776 := root129_rup_cert (5845074564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082P08AtanUp = N3.frac (1461268641) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5845074564 : Int) * 274877906944 = (1461268641 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082P08AtanRatio) = q11EdgeS000G003082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082P08AtanH0 : Rat := ((8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G003082P08AtanH1 : Rat := ((2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G003082P08AtanH2 : Rat := ((1224400300068751392246634395162208223173628673832429225199590390908992598013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G003082P08AtanH3 : Rat := ((144685481851718077590830584921425228846571333879279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G003082P08AtanH4 : Rat := ((13297876531691097654999215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082P08AtanP1 : Rat := ((34164896647029640969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082P08AtanP2 : Rat := ((1167240162902217203893804740473043258961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082P08AtanP3 : Rat := ((39878639527816292467661304492032063777567036124341521973209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082P08AtanP4 : Rat := ((1362449597891994555278379235134201176199638069451680426558548475128443706799521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082P08AtanP5 : Rat := ((46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082P08AtanP6 : Rat := ((1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082P08AtanH6_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 6 0 = q11EdgeS000G003082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082P08AtanH5_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 5 1 = q11EdgeS000G003082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34164896647029640969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH6)) = q11EdgeS000G003082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 5 0 q11EdgeS000G003082P08AtanH6 q11EdgeS000G003082P08AtanH5 q11EdgeS000G003082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be1f04471a4c11a8 : q11EdgeS000G003082P08AtanH4 = N3.frac (13297876531691097654999215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanH4_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 4 2 = q11EdgeS000G003082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH4 = N3.frac (13297876531691097654999215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be1f04471a4c11a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34164896647029640969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-34164896647029640969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH5) = N3.frac (-34164896647029640969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-34164896647029640969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297876531691097654999215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH5)) = N3.frac (13297876531691097654999215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297876531691097654999215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297876531691097654999215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH5)) = q11EdgeS000G003082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 4 1 q11EdgeS000G003082P08AtanH5 q11EdgeS000G003082P08AtanH4 q11EdgeS000G003082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9f53ba7fb426961e : q11EdgeS000G003082P08AtanH3 = N3.frac (144685481851718077590830584921425228846571333879279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanH3_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 3 3 = q11EdgeS000G003082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH3 = N3.frac (144685481851718077590830584921425228846571333879279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f53ba7fb426961e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH4 = N3.frac (13297876531691097654999215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be1f04471a4c11a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-34164896647029640969 : Int) * (13297876531691097654999215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-454320577330187333459073926684299909426839335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH4) = N3.frac (-454320577330187333459073926684299909426839335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-454320577330187333459073926684299909426839335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685481851718077590830584921425228846571333879279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH4)) = N3.frac (144685481851718077590830584921425228846571333879279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685481851718077590830584921425228846571333879279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685481851718077590830584921425228846571333879279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH4)) = q11EdgeS000G003082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 3 2 q11EdgeS000G003082P08AtanH4 q11EdgeS000G003082P08AtanH3 q11EdgeS000G003082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f34855f6a73bc26d : q11EdgeS000G003082P08AtanH2 = N3.frac (1224400300068751392246634395162208223173628673832429225199590390908992598013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanH2_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 2 4 = q11EdgeS000G003082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH2 = N3.frac (1224400300068751392246634395162208223173628673832429225199590390908992598013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f34855f6a73bc26d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH3 = N3.frac (144685481851718077590830584921425228846571333879279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f53ba7fb426961e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-34164896647029640969 : Int) * (144685481851718077590830584921425228846571333879279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-4943164533789630918154570526861658963533340474942555736541317358581351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH3) = N3.frac (-4943164533789630918154570526861658963533340474942555736541317358581351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-4943164533789630918154570526861658963533340474942555736541317358581351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224400300068751392246634395162208223173628673832429225199590390908992598013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH3)) = N3.frac (1224400300068751392246634395162208223173628673832429225199590390908992598013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224400300068751392246634395162208223173628673832429225199590390908992598013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224400300068751392246634395162208223173628673832429225199590390908992598013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH3)) = q11EdgeS000G003082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 2 3 q11EdgeS000G003082P08AtanH3 q11EdgeS000G003082P08AtanH2 q11EdgeS000G003082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e85dc31dd4da765 : q11EdgeS000G003082P08AtanH1 = N3.frac (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanH1_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 1 5 = q11EdgeS000G003082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH1 = N3.frac (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e85dc31dd4da765
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH2 = N3.frac (1224400300068751392246634395162208223173628673832429225199590390908992598013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f34855f6a73bc26d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34164896647029640969 : Int) * (1224400300068751392246634395162208223173628673832429225199590390908992598013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-41831509706440970721781549802198490075481870741355252485024871797998895571591793893829932794597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH2) = N3.frac (-41831509706440970721781549802198490075481870741355252485024871797998895571591793893829932794597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-41831509706440970721781549802198490075481870741355252485024871797998895571591793893829932794597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH2)) = N3.frac (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH2)) = q11EdgeS000G003082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 1 4 q11EdgeS000G003082P08AtanH2 q11EdgeS000G003082P08AtanH1 q11EdgeS000G003082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e575298332006a42 : q11EdgeS000G003082P08AtanH0 = N3.frac (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanH0_exact : hsum (-q11EdgeS000G003082P08AtanDown ^ 2) 0 6 = q11EdgeS000G003082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge8 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (-34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082P08AtanH0 = N3.frac (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e575298332006a42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082P08AtanH1 = N3.frac (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6e85dc31dd4da765
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34164896647029640969 : Int) * (2467023194978944704195528289076030493876048241451192594036348032162865784381068243482627380478950683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-84285592482280500118012863131477094772250680256478130905911018394859002371606333909703795722067648453928387683347331827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH1) = N3.frac (-84285592482280500118012863131477094772250680256478130905911018394859002371606333909703795722067648453928387683347331827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-84285592482280500118012863131477094772250680256478130905911018394859002371606333909703795722067648453928387683347331827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH1)) = N3.frac (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082P08AtanDown ^ 2)) * q11EdgeS000G003082P08AtanH1)) = q11EdgeS000G003082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082P08AtanDown ^ 2) 0 5 q11EdgeS000G003082P08AtanH1 q11EdgeS000G003082P08AtanH0 q11EdgeS000G003082P08AtanH1_exact hBridge33
theorem q11EdgeS000G003082P08AtanP0_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eea2b307d36528cc : q11EdgeS000G003082P08AtanP1 = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP1_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP1 = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eea2b307d36528cc
  have hBridge2 : q11EdgeS000G003082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP0 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34164896647029640969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (34164896647029640969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP0 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 0 q11EdgeS000G003082P08AtanP0 q11EdgeS000G003082P08AtanP1 q11EdgeS000G003082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_309c08e0dc3662a1 : q11EdgeS000G003082P08AtanP2 = N3.frac (1167240162902217203893804740473043258961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP2_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP2 = N3.frac (1167240162902217203893804740473043258961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_309c08e0dc3662a1
  have hBridge2 : q11EdgeS000G003082P08AtanP1 = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eea2b307d36528cc
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34164896647029640969 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1167240162902217203893804740473043258961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP1 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (1167240162902217203893804740473043258961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1167240162902217203893804740473043258961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1167240162902217203893804740473043258961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP1 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 1 q11EdgeS000G003082P08AtanP1 q11EdgeS000G003082P08AtanP2 q11EdgeS000G003082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbc7e0f6db040ad4 : q11EdgeS000G003082P08AtanP3 = N3.frac (39878639527816292467661304492032063777567036124341521973209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP3_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP3 = N3.frac (39878639527816292467661304492032063777567036124341521973209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbc7e0f6db040ad4
  have hBridge2 : q11EdgeS000G003082P08AtanP2 = N3.frac (1167240162902217203893804740473043258961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_309c08e0dc3662a1
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1167240162902217203893804740473043258961 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39878639527816292467661304492032063777567036124341521973209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP2 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (39878639527816292467661304492032063777567036124341521973209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39878639527816292467661304492032063777567036124341521973209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39878639527816292467661304492032063777567036124341521973209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP2 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 2 q11EdgeS000G003082P08AtanP2 q11EdgeS000G003082P08AtanP3 q11EdgeS000G003082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8c78c123970ddde8 : q11EdgeS000G003082P08AtanP4 = N3.frac (1362449597891994555278379235134201176199638069451680426558548475128443706799521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP4_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP4 = N3.frac (1362449597891994555278379235134201176199638069451680426558548475128443706799521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c78c123970ddde8
  have hBridge2 : q11EdgeS000G003082P08AtanP3 = N3.frac (39878639527816292467661304492032063777567036124341521973209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbc7e0f6db040ad4
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39878639527816292467661304492032063777567036124341521973209 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1362449597891994555278379235134201176199638069451680426558548475128443706799521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP3 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (1362449597891994555278379235134201176199638069451680426558548475128443706799521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1362449597891994555278379235134201176199638069451680426558548475128443706799521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1362449597891994555278379235134201176199638069451680426558548475128443706799521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP3 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 3 q11EdgeS000G003082P08AtanP3 q11EdgeS000G003082P08AtanP4 q11EdgeS000G003082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bacf8a32fb314816 : q11EdgeS000G003082P08AtanP5 = N3.frac (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP5_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP5 = N3.frac (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bacf8a32fb314816
  have hBridge2 : q11EdgeS000G003082P08AtanP4 = N3.frac (1362449597891994555278379235134201176199638069451680426558548475128443706799521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8c78c123970ddde8
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1362449597891994555278379235134201176199638069451680426558548475128443706799521 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP4 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP4 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 4 q11EdgeS000G003082P08AtanP4 q11EdgeS000G003082P08AtanP5 q11EdgeS000G003082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9116b054967a285 : q11EdgeS000G003082P08AtanP6 = N3.frac (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanP6_exact : (q11EdgeS000G003082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G003082P08AtanP6 = N3.frac (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9116b054967a285
  have hBridge2 : q11EdgeS000G003082P08AtanP5 = N3.frac (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bacf8a32fb314816
  have hBridge3 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5845074563 : Int) * (5845074563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34164896647029640969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082P08AtanDown ^ 2) = (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanDown) := pow_two q11EdgeS000G003082P08AtanDown
  have hBridge10 : (q11EdgeS000G003082P08AtanDown ^ 2) = N3.frac (34164896647029640969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46547949698767087376067733957992069585045327449526766743673519653624258004799485585037576691175849 : Int) * (34164896647029640969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082P08AtanP5 * (q11EdgeS000G003082P08AtanDown ^ 2)) = N3.frac (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082P08AtanP5 * (q11EdgeS000G003082P08AtanDown ^ 2)) = q11EdgeS000G003082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082P08AtanDown ^ 2) 5 q11EdgeS000G003082P08AtanP5 q11EdgeS000G003082P08AtanP6 q11EdgeS000G003082P08AtanP5_exact hBridge19
def q11EdgeS000G003082P08AtanSeries : QI := ⟨((821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Rat) / (45045 * 2 ^ 520)), ((821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P08AtanShifted : QI := ⟨((821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Rat) / (45045 * 2 ^ 520)), ((821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G003082P08AtanPositive : QI := ⟨((4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G003082P08AtanValue : QI := ⟨((1721263806675 : Rat) / 1099511627776), ((1721263806677 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_834afdb7d01c69df : q11EdgeS000G003082P08AtanSeries.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6db2150d2ff190d9 : q11EdgeS000G003082P08AtanSeries.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanSeries_exact : atser q11EdgeS000G003082P08AtanRatio = q11EdgeS000G003082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082P08AtanRatio q11EdgeS000G003082P08AtanDown q11EdgeS000G003082P08AtanUp q11EdgeS000G003082P08AtanH0 q11EdgeS000G003082P08AtanP6 q11EdgeS000G003082P08AtanSeries
    q11EdgeS000G003082P08AtanDown_exact q11EdgeS000G003082P08AtanUp_exact q11EdgeS000G003082P08AtanH0_exact q11EdgeS000G003082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08AtanDown = N3.frac (5845074563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082P08AtanUp = N3.frac (1461268641) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G003082P08AtanH0 = N3.frac (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e575298332006a42
  have hBridge7 : q11EdgeS000G003082P08AtanP6 = N3.frac (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9116b054967a285
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5845074563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5845074563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5845074563 : Int) * (8947411541978655982657641918127304667457658321473002993827328759394949151285983133057811445319955518276950562497886717216013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (52298287608712048773159951913208437107507932534387126490442965345777764554860138749483258087489937396172085322064939392054891762577319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) = N3.frac (52298287608712048773159951913208437107507932534387126490442965345777764554860138749483258087489937396172085322064939392054891762577319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5845074563 : Int) * (1590305890589512049862607266521425612062854879360170266272208812034515471448210822340743400668801163662016568913757681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) = N3.frac (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat)) = N3.frac (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((52298287608712048773159951913208437107507932534387126490442965345777764554860138749483258087489937396172085322064939392054891762577319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) - ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat))) = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((52298287608712048773159951913208437107507932534387126490442965345777764554860138749483258087489937396172085322064939392054891762577319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9295456508473817957233913378403346339565299012508564938736624561047394660191889849525191369759326869425652976242341561958968403 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (821921752753449639846740345924641511318104324956760246791432146175174737336811028254188895593093738796675792434562147953132965688764475608978846646833814204267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) + ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat))) = N3.frac (821921752753449639846740345924641511318104324956760246791432146175174737336811028254188895593093738796675792434562147953132965688764475608978846646833814204267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1461268641 : Int) * 1099511627776 - (5845074563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082P08AtanUp - q11EdgeS000G003082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((821921752753449639846740345924641511318104324956760246791432146175174737336811028254188895593093738796675792434562147953132965688764475608978846646833814204267 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) + ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P08AtanUp - q11EdgeS000G003082P08AtanDown)) = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082P08AtanSeries.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_834afdb7d01c69df
  have hBridge52 : q11EdgeS000G003082P08AtanSeries.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6db2150d2ff190d9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) - ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat))) = q11EdgeS000G003082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanH0) + ((q11EdgeS000G003082P08AtanDown * q11EdgeS000G003082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G003082P08AtanUp - q11EdgeS000G003082P08AtanDown)) = q11EdgeS000G003082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_99a2f46fd9c8d3f6 : q11EdgeS000G003082P08AtanShifted.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e61a3c8c5625190f : q11EdgeS000G003082P08AtanShifted.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanShifted_exact : atanS q11EdgeS000G003082P08AtanReduced = q11EdgeS000G003082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082P08AtanReduced q11EdgeS000G003082P08AtanRatio q11EdgeS000G003082P08AtanIndex q11EdgeS000G003082P08AtanSeries q11EdgeS000G003082P08AtanShifted
    q11EdgeS000G003082P08AtanIndex_exact q11EdgeS000G003082P08AtanRatio_exact q11EdgeS000G003082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08AtanSeries.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_834afdb7d01c69df
  have hBridge5 : q11EdgeS000G003082P08AtanSeries.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6db2150d2ff190d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082P08AtanSeries.lo) = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082P08AtanSeries.hi) = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082P08AtanShifted.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a2f46fd9c8d3f6
  have hBridge17 : q11EdgeS000G003082P08AtanShifted.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e61a3c8c5625190f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082P08AtanSeries.lo) = q11EdgeS000G003082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082P08AtanSeries.hi) = q11EdgeS000G003082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1036686aa6a48aa0 : q11EdgeS000G003082P08AtanPositive.lo = N3.frac (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_793cba5099b9bc7e : q11EdgeS000G003082P08AtanPositive.hi = N3.frac (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082P08AtanPositive_exact : atanP q11EdgeS000G003082P08AtanMagnitude = q11EdgeS000G003082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082P08AtanMagnitude q11EdgeS000G003082P08AtanReduced q11EdgeS000G003082P08AtanShifted q11EdgeS000G003082P08AtanPositive
    q11EdgeS000G003082P08AtanReduced_exact q11EdgeS000G003082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08AtanMagnitude = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (5781949548026590609271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5751212332176590609270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082P08AtanShifted.lo = N3.frac (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99a2f46fd9c8d3f6
  have hBridge24 : q11EdgeS000G003082P08AtanShifted.hi = N3.frac (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e61a3c8c5625190f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (821921752894068803295724215987225558534137501199205850127775771665625462583135898229325237951412927209170788275456552065496727017089929673452387458455655182187 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P08AtanShifted.hi) = N3.frac (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (821921752753449639846740345860223997714380766513129227079096956041987215180126673228744087385035293801545995777352571760700830483644700483619419622458163171477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P08AtanShifted.lo) = N3.frac (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082P08AtanPositive.lo = N3.frac (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1036686aa6a48aa0
  have hBridge46 : q11EdgeS000G003082P08AtanPositive.hi = N3.frac (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793cba5099b9bc7e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082P08AtanShifted.hi) = q11EdgeS000G003082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082P08AtanShifted.lo) = q11EdgeS000G003082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082P08AtanValue_exact : atanI q11EdgeS000G003082P08AtanArgument = q11EdgeS000G003082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082P08AtanArgument q11EdgeS000G003082P08AtanMagnitude q11EdgeS000G003082P08AtanPositive q11EdgeS000G003082P08AtanValue
    q11EdgeS000G003082P08AtanMagnitude_exact q11EdgeS000G003082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08AtanArgument = N3.frac (5781949548026590609271) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (5781949548026590609271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781949548026590609271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082P08AtanPositive.lo = N3.frac (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1036686aa6a48aa0
  have hBridge10 : q11EdgeS000G003082P08AtanPositive.hi = N3.frac (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_793cba5099b9bc7e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1721263806675 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1591175084310920275248103985725099453631130468526848770024173017823666300494441351520634893071987717896022363742044002050328490606297945272577329018729805760112748749737951232 rfl
  have hInt13 : (4616597682375485830023529649798176860145535124241173408003036816369343501817334009220655263217967183447184860357280569289732139039649018994570542537765994673152950895892093057 : Int) * 1099511627776 < ((1721263806675 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1357822514342713935446778612146884622600842350753348298821324175694140636686529954973703133104419337281211449988474865921875335815890205329166341486539032639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G003082P08AtanPositive.lo) = N3.frac (1721263806675) 1099511627776 := root129_rdn_cert (1721263806675 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1721263806677 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1591175100523206026614899645711916700300111497667320992118904581524898167061675561459870422937947167532607227878613367706157854709268983860391040525217031865878453218101428223 rfl
  have hInt17 : (4616597682378167927729791206359236046076705702976956603817711825111886268918973627928276134424379425870762675223004980898946476911200882995187347952149226457249735349492655999 : Int) * 1099511627776 ≤ (1721263806677 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1357822498130428184079982952160067375931861321612876076726592611992908770119295745034467603238459887644626585851905500266045971712919166741352629980051806534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G003082P08AtanPositive.hi) = N3.frac (1721263806677) 1099511627776 := root129_rup_cert (1721263806677 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082P08AtanValue.lo = N3.frac (1721263806675) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082P08AtanValue.hi = N3.frac (1721263806677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721263806675 : Int) * 1099511627776 = (1721263806675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082P08AtanPositive.lo) = q11EdgeS000G003082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721263806677 : Int) * 1099511627776 = (1721263806677 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082P08AtanPositive.hi) = q11EdgeS000G003082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082P08 : EV := ⟨⟨((-538059330303 : Rat) / 549755813888), ((-1076118658625 : Rat) / 1099511627776)⟩, ⟨((319539911833 : Rat) / 2199023255552), ((319539915257 : Rat) / 2199023255552)⟩, ⟨((1721263806675 : Rat) / 1099511627776), ((1721263806677 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082P08AtU_exact : edge q11EdgeS000G003082P08U q11EdgeS000G003082Y = q11EdgeS000G003082P08 := by
  refine q11Edge082_exact q11EdgeS000G003082P08U q11EdgeS000G003082Y q11EdgeS000G003082P08LogArgument q11EdgeS000G003082P08AtanArgument q11EdgeS000G003082P08LogValue q11EdgeS000G003082P08AtanValue q11EdgeS000G003082P08
    q11EdgeS000G003082P08LogArgument_exact q11EdgeS000G003082P08AtanArgument_exact q11EdgeS000G003082P08LogValue_exact q11EdgeS000G003082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082P08U = N3.frac (5781949548026590609271) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (5781949548026590609271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5781949548026590609271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082P08LogValue.lo = N3.frac (319539911833) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082P08LogValue.hi = N3.frac (319539915257) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319539911833 : Int) * (2199023255552 : Int) = (319539911833 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) = N3.frac (319539911833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319539915257 : Int) * (2199023255552 : Int) = (319539915257 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) = N3.frac (319539915257) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082P08AtanValue.lo = N3.frac (1721263806675) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082P08AtanValue.hi = N3.frac (1721263806677) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319539911833 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879483343719 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879483343719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5781949548026590609271 : Int) * (-1879483343719 : Int) * (10995195512914132082086683607040000 : Int) = (-10867077869739577296236184521018849 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10867077869739577296236184521018849) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1721263806675 : Int) * (8589996494464165689130221568 : Int) = (82666964313378352810546875 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.lo) = N3.frac (82666964313378352810546875) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10867077869739577296236184521018849 : Int) * 8589996494464165689130221568 + (82666964313378352810546875 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (-10761264155418453004638684521018849 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.lo)) = N3.frac (-10761264155418453004638684521018849) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319539915257 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879483340295 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879483340295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5781949548026590609271 : Int) * (-1879483340295 : Int) * (2199039102582826416417336721408000 : Int) = (-2173415569988436408758627654974989 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2173415569988436408758627654974989) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1721263806677 : Int) * (8589996494464165689130221568 : Int) = (82666964313474406610078125 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.hi) = N3.frac (82666964313474406610078125) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2173415569988436408758627654974989 : Int) * 8589996494464165689130221568 + (82666964313474406610078125 : Int) * 2199039102582826416417336721408000) * (2199039102582826416417336721408000 : Int) = (-2152252827124186960666447654974989 : Int) * 2199039102582826416417336721408000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.hi)) = N3.frac (-2152252827124186960666447654974989) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1076118660606 : Int) * 10995195512914132082086683607040000 ≤ (-10761264155418453004638684521018849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6591878506057912351612082298290176 rfl
  have hInt80 : (-10761264155418453004638684521018849 : Int) * 1099511627776 < ((-1076118660606 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4403317006856219730474601308749823 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.lo))) = N3.frac (-1076118660606) 1099511627776 := root129_rdn_cert (-1076118660606 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199039102582826416417336721408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1076118658625 : Int)-1) * 2199039102582826416417336721408000 < (-2152252827124186960666447654974989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 741245275902950343901438107713535 rfl
  have hInt84 : (-2152252827124186960666447654974989 : Int) * 1099511627776 ≤ (-1076118658625 : Int) * 2199039102582826416417336721408000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457793826679876072515898613694464 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.hi))) = N3.frac (-1076118658625) 1099511627776 := root129_rup_cert (-1076118658625 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082P08.g.lo = N3.frac (-538059330303) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1076118660606 : Int) * 549755813888 = (-538059330303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.lo))) = q11EdgeS000G003082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082P08.g.hi = N3.frac (-1076118658625) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1076118658625 : Int) * 1099511627776 = (-1076118658625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082P08AtanValue.hi))) = q11EdgeS000G003082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082P08.l.lo = N3.frac (319539911833) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319539911833 : Int) * 2199023255552 = (319539911833 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.lo) = q11EdgeS000G003082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082P08.l.hi = N3.frac (319539915257) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319539915257 : Int) * 2199023255552 = (319539915257 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082P08LogValue.hi) = q11EdgeS000G003082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082P08.a.lo = N3.frac (1721263806675) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721263806675 : Int) * 1099511627776 = (1721263806675 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082P08AtanValue.lo = q11EdgeS000G003082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082P08.a.hi = N3.frac (1721263806677) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721263806677 : Int) * 1099511627776 = (1721263806677 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082P08AtanValue.hi = q11EdgeS000G003082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082P08_exact : edge (q11EdgeS000G003082X - pinnedEdge 8) q11EdgeS000G003082Y = q11EdgeS000G003082P08 := by
  rw [q11EdgeS000G003082P08U_exact]
  exact q11EdgeS000G003082P08AtU_exact

end Li2Lean.P0.Q11Data
end
