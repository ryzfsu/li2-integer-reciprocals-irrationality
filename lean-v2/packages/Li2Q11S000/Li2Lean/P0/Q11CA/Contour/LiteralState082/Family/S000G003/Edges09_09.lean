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
def q11EdgeS000G003082F00U : Rat := ((14532012603985358238021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082F00LogArgument : Rat := ((211180335098827521767975522414561849689996441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082F00AtanArgument : Rat := ((14532012603985358238021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082F00U_exact : q11EdgeS000G003082X + frequencyEdge 0 = q11EdgeS000G003082F00U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 2 + (1 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (14532012603985358238021 : Int) * 5000036031976438645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G003082X + frequencyEdge 0) = N3.frac (14532012603985358238021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082F00U = N3.frac (14532012603985358238021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532012603985358238021 : Int) * 5000036031976438645000 = (14532012603985358238021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X + frequencyEdge 0) = q11EdgeS000G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082F00LogArgument_exact : q11EdgeS000G003082F00U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082F00LogArgument := by
  have hBridge1 : q11EdgeS000G003082F00U = N3.frac (14532012603985358238021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532012603985358238021 : Int) * (14532012603985358238021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (211179390322389312276753022414561849689996441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082F00U * q11EdgeS000G003082F00U) = N3.frac (211179390322389312276753022414561849689996441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00U ^ 2) = (q11EdgeS000G003082F00U * q11EdgeS000G003082F00U) := pow_two q11EdgeS000G003082F00U
  have hBridge8 : (q11EdgeS000G003082F00U ^ 2) = N3.frac (211179390322389312276753022414561849689996441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211179390322389312276753022414561849689996441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082F00U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082F00LogArgument = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 = (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082F00U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082F00AtanArgument_exact : q11EdgeS000G003082F00U / q11EdgeS000G003082Y = q11EdgeS000G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G003082F00U = N3.frac (14532012603985358238021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532012603985358238021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (14532012603985358238021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082F00U / q11EdgeS000G003082Y) = N3.frac (14532012603985358238021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082F00AtanArgument = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532012603985358238021 : Int) * 30737215850000000000 = (14532012603985358238021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082F00U / q11EdgeS000G003082Y) = q11EdgeS000G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082F00LogK : Int := 3
def q11EdgeS000G003082F00LogDown : Rat := ((290239859317 : Rat) / 274877906944)
def q11EdgeS000G003082F00LogUp : Rat := ((1160959437269 : Rat) / 1099511627776)
def q11EdgeS000G003082F00LogY : Rat := ((15361952373 : Rat) / 565117766261)
theorem q11EdgeS000G003082F00LogK_exact : logRed q11EdgeS000G003082F00LogArgument = q11EdgeS000G003082F00LogK := by
  have hBridge1 : q11EdgeS000G003082F00LogArgument = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7254051327404818207881659109084420778746839 : Int) * 211180335098827521767975522414561849689996441 + (61275636449720061988372554093852374175152574 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082F00LogArgument.num = (211180335098827521767975522414561849689996441 : Int) ∧ q11EdgeS000G003082F00LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-7254051327404818207881659109084420778746839) (61275636449720061988372554093852374175152574) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211180335098827521767975522414561849689996441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211180335098827521767975522414561849689996441 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211180335098827521767975522414561849689996441 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200002882568501518208600547339595488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211180335098827521767975522414561849689996441 : Int) * 1 * (200002882568501518208600547339595488200000000 : Int) = (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082F00LogArgument / pow2z (3 : Int)) = N3.frac (211180335098827521767975522414561849689996441) (200002882568501518208600547339595488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200002882568501518208600547339595488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200002882568501518208600547339595488199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211180335098827521767975522414561849689996441 : Int) * 3 ≤ (4 : Int) * 200002882568501518208600547339595488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166470524977523507530475622114696403730010677 rfl
  have hBridge42 : (q11EdgeS000G003082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200002882568501518208600547339595488200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200002882568501518208600547339595488199999999 rfl
  have hInt45 : (2 : Int) * 200002882568501518208600547339595488200000000 ≤ (211180335098827521767975522414561849689996441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233535240159479528886725472564494572669989323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211180335098827521767975522414561849689996441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G003082F00LogDown_exact : rdn (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK) = q11EdgeS000G003082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogArgument = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200002882568501518208600547339595488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211180335098827521767975522414561849689996441 : Int) * 1 * (200002882568501518208600547339595488200000000 : Int) = (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK) = N3.frac (211180335098827521767975522414561849689996441) (200002882568501518208600547339595488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200002882568501518208600547339595488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160959437268 : Int) * 200002882568501518208600547339595488200000000 ≤ (211180335098827521767975522414561849689996441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87585246714293160985300763053693589956745216 rfl
  have hInt18 : (211180335098827521767975522414561849689996441 : Int) * 1099511627776 < ((1160959437268 : Int)+1) * 200002882568501518208600547339595488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112417635854208357223299784285901898243254783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK)) = N3.frac (1160959437268) 1099511627776 := root129_rdn_cert (1160959437268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F00LogDown = N3.frac (290239859317) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160959437268 : Int) * 274877906944 = (290239859317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK)) = q11EdgeS000G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F00LogUp_exact : rup (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK) = q11EdgeS000G003082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogArgument = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200002882568501518208600547339595488200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211180335098827521767975522414561849689996441 : Int) * 1 * (200002882568501518208600547339595488200000000 : Int) = (211180335098827521767975522414561849689996441 : Int) * 25000360321062689776075068417449436025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK) = N3.frac (211180335098827521767975522414561849689996441) (200002882568501518208600547339595488200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200002882568501518208600547339595488200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160959437269 : Int)-1) * 200002882568501518208600547339595488200000000 < (211180335098827521767975522414561849689996441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87585246714293160985300763053693589956745215 rfl
  have hInt18 : (211180335098827521767975522414561849689996441 : Int) * 1099511627776 ≤ (1160959437269 : Int) * 200002882568501518208600547339595488200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112417635854208357223299784285901898243254784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK)) = N3.frac (1160959437269) 1099511627776 := root129_rup_cert (1160959437269 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F00LogUp = N3.frac (1160959437269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160959437269 : Int) * 1099511627776 = (1160959437269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082F00LogArgument / pow2z q11EdgeS000G003082F00LogK)) = q11EdgeS000G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F00LogY_exact : logCoordinate q11EdgeS000G003082F00LogDown = q11EdgeS000G003082F00LogY := by
  have hBridge1 : q11EdgeS000G003082F00LogDown = N3.frac (290239859317) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((290239859317 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15361952373 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082F00LogDown - (1 : Rat)) = N3.frac (15361952373) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((290239859317 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (565117766261 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082F00LogDown + (1 : Rat)) = N3.frac (565117766261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15361952373 : Int) * 274877906944 * (565117766261 : Int) = (15361952373 : Int) * 274877906944 * (565117766261 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082F00LogDown - (1 : Rat)) / (q11EdgeS000G003082F00LogDown + (1 : Rat))) = N3.frac (15361952373) (565117766261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082F00LogDown = ((q11EdgeS000G003082F00LogDown - (1 : Rat)) / (q11EdgeS000G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082F00LogDown = N3.frac (15361952373) (565117766261) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt23 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15361952373 : Int) * 565117766261 = (15361952373 : Int) * 565117766261 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082F00LogDown = q11EdgeS000G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082F00LogH0 : Rat := ((1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292 : Rat) / 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385)
def q11EdgeS000G003082F00LogH1 : Rat := ((4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649 : Rat) / 12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555)
def q11EdgeS000G003082F00LogH2 : Rat := ((2509306964020530732740174881083997196818176833358072372338513538577707872 : Rat) / 12539912181577457523192713267437323215330189581036071867375655271503650985)
def q11EdgeS000G003082F00LogH3 : Rat := ((1122530665169577684492402043856252646202487713415 : Rat) / 7853198390331387428665209890847709810325130407357)
def q11EdgeS000G003082F00LogH4 : Rat := ((3515062893408437412101492 : Rat) / 31616450884638400762091979)
def q11EdgeS000G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F00LogP1 : Rat := ((235989580710320331129 : Rat) / 319358089743822229920121)
def q11EdgeS000G003082F00LogP2 : Rat := ((55691082203832793721742244455212206414641 : Rat) / 101989589484823213359288440140879348186040654641)
def q11EdgeS000G003082F00LogP3 : Rat := ((13142515138586483332579458246619960770878434111190492993659689 : Rat) / 32571200471629759800500553941395644715143349561132654200975727977931561)
def q11EdgeS000G003082F00LogP4 : Rat := ((3101496637034061700441072834048861177378598176748877159632532457693724788019158881 : Rat) / 10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881)
def q11EdgeS000G003082F00LogP5 : Rat := ((731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649 : Rat) / 3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601)
def q11EdgeS000G003082F00LogP6 : Rat := ((172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721 : Rat) / 1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721)
theorem q11EdgeS000G003082F00LogH6_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 6 0 = q11EdgeS000G003082F00LogH6 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082F00LogH5_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 5 1 = q11EdgeS000G003082F00LogH5 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319358089743822229920121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH6)) = q11EdgeS000G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 5 0 q11EdgeS000G003082F00LogH6 q11EdgeS000G003082F00LogH5 q11EdgeS000G003082F00LogH6_exact hBridge32
theorem q11EdgeS000G003082F00LogH4_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 4 2 = q11EdgeS000G003082F00LogH4 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH4 = N3.frac (3515062893408437412101492) (31616450884638400762091979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3512938987182044529121331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (1 : Int) * (3512938987182044529121331 : Int) = (235989580710320331129 : Int) * 319358089743822229920121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH5) = N3.frac (235989580710320331129) (3512938987182044529121331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3512938987182044529121331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31616450884638400762091979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3512938987182044529121331 + (235989580710320331129 : Int) * 9) * (31616450884638400762091979 : Int) = (3515062893408437412101492 : Int) * 9 * 3512938987182044529121331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH5)) = N3.frac (3515062893408437412101492) (31616450884638400762091979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31616450884638400762091979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31616450884638400762091979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3515062893408437412101492 : Int) * 31616450884638400762091979 = (3515062893408437412101492 : Int) * 31616450884638400762091979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH5)) = q11EdgeS000G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 4 1 q11EdgeS000G003082F00LogH5 q11EdgeS000G003082F00LogH4 q11EdgeS000G003082F00LogH5_exact hBridge32
theorem q11EdgeS000G003082F00LogH3_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 3 3 = q11EdgeS000G003082F00LogH3 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH3 = N3.frac (1122530665169577684492402043856252646202487713415) (7853198390331387428665209890847709810325130407357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH4 = N3.frac (3515062893408437412101492) (31616450884638400762091979) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31616450884638400762091979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1121885484333055346952172841549672830046447201051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (3515062893408437412101492 : Int) * (1121885484333055346952172841549672830046447201051 : Int) = (92168690931762505747028900939973736577216052 : Int) * 319358089743822229920121 * 31616450884638400762091979 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH4) = N3.frac (92168690931762505747028900939973736577216052) (1121885484333055346952172841549672830046447201051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1121885484333055346952172841549672830046447201051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7853198390331387428665209890847709810325130407357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1121885484333055346952172841549672830046447201051 + (92168690931762505747028900939973736577216052 : Int) * 7) * (7853198390331387428665209890847709810325130407357 : Int) = (1122530665169577684492402043856252646202487713415 : Int) * 7 * 1121885484333055346952172841549672830046447201051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH4)) = N3.frac (1122530665169577684492402043856252646202487713415) (7853198390331387428665209890847709810325130407357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7853198390331387428665209890847709810325130407357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7853198390331387428665209890847709810325130407357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1122530665169577684492402043856252646202487713415 : Int) * 7853198390331387428665209890847709810325130407357 = (1122530665169577684492402043856252646202487713415 : Int) * 7853198390331387428665209890847709810325130407357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH4)) = q11EdgeS000G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 3 2 q11EdgeS000G003082F00LogH4 q11EdgeS000G003082F00LogH3 q11EdgeS000G003082F00LogH4_exact hBridge32
theorem q11EdgeS000G003082F00LogH2_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 2 4 = q11EdgeS000G003082F00LogH2 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH2 = N3.frac (2509306964020530732740174881083997196818176833358072372338513538577707872) (12539912181577457523192713267437323215330189581036071867375655271503650985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH3 = N3.frac (1122530665169577684492402043856252646202487713415) (7853198390331387428665209890847709810325130407357) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7853198390331387428665209890847709810325130407357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2507982436315491504638542653487464643066037916207214373475131054300730197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (1122530665169577684492402043856252646202487713415 : Int) * (2507982436315491504638542653487464643066037916207214373475131054300730197 : Int) = (264905541007845620326445519306510750427783430171599772676496855395535 : Int) * 319358089743822229920121 * 7853198390331387428665209890847709810325130407357 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH3) = N3.frac (264905541007845620326445519306510750427783430171599772676496855395535) (2507982436315491504638542653487464643066037916207214373475131054300730197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2507982436315491504638542653487464643066037916207214373475131054300730197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12539912181577457523192713267437323215330189581036071867375655271503650985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2507982436315491504638542653487464643066037916207214373475131054300730197 + (264905541007845620326445519306510750427783430171599772676496855395535 : Int) * 5) * (12539912181577457523192713267437323215330189581036071867375655271503650985 : Int) = (2509306964020530732740174881083997196818176833358072372338513538577707872 : Int) * 5 * 2507982436315491504638542653487464643066037916207214373475131054300730197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH3)) = N3.frac (2509306964020530732740174881083997196818176833358072372338513538577707872) (12539912181577457523192713267437323215330189581036071867375655271503650985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12539912181577457523192713267437323215330189581036071867375655271503650985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12539912181577457523192713267437323215330189581036071867375655271503650985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2509306964020530732740174881083997196818176833358072372338513538577707872 : Int) * 12539912181577457523192713267437323215330189581036071867375655271503650985 = (2509306964020530732740174881083997196818176833358072372338513538577707872 : Int) * 12539912181577457523192713267437323215330189581036071867375655271503650985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH3)) = q11EdgeS000G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 2 3 q11EdgeS000G003082F00LogH3 q11EdgeS000G003082F00LogH2 q11EdgeS000G003082F00LogH3_exact hBridge32
theorem q11EdgeS000G003082F00LogH1_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 1 5 = q11EdgeS000G003082F00LogH1 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH1 = N3.frac (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649) (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH2 = N3.frac (2509306964020530732740174881083997196818176833358072372338513538577707872) (12539912181577457523192713267437323215330189581036071867375655271503650985) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12539912181577457523192713267437323215330189581036071867375655271503650985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (2509306964020530732740174881083997196818176833358072372338513538577707872 : Int) * (4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185 : Int) = (592170298312691912583815198547884466251251974576696642234752048337906594878140731336869947488 : Int) * 319358089743822229920121 * 12539912181577457523192713267437323215330189581036071867375655271503650985 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH2) = N3.frac (592170298312691912583815198547884466251251974576696642234752048337906594878140731336869947488) (4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185 + (592170298312691912583815198547884466251251974576696642234752048337906594878140731336869947488 : Int) * 3) * (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 : Int) = (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649 : Int) * 3 * 4004722399863863281988931815292984442163890244775436411003407185918225902159568826371956412969185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH2)) = N3.frac (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649) (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649 : Int) * 12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 = (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649 : Int) * 12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH2)) = q11EdgeS000G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 1 4 q11EdgeS000G003082F00LogH2 q11EdgeS000G003082F00LogH1 q11EdgeS000G003082F00LogH2_exact hBridge32
theorem q11EdgeS000G003082F00LogH0_exact : hsum (q11EdgeS000G003082F00LogY ^ 2) 0 6 = q11EdgeS000G003082F00LogH0 := by
  have hBridge1 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt2 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge6 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge8 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F00LogH0 = N3.frac (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292) (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F00LogH1 = N3.frac (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649) (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555) := rfl
  have hInt19 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (235989580710320331129 : Int) * (4006498910758801357726683260888628095562644000699166500930111442063239621944203248565967022811649 : Int) * (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) = (315163999355441548890506446200563402533780008348368650347981288340226432611734458427199128763542218887028271426173907 : Int) * 319358089743822229920121 * 12014167199591589845966795445878953326491670734326309233010221557754677706478706479115869238907555 := rfl
  have hBridge23 : ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH1) = N3.frac (315163999355441548890506446200563402533780008348368650347981288340226432611734458427199128763542218887028271426173907) (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 + (315163999355441548890506446200563402533780008348368650347981288340226432611734458427199128763542218887028271426173907 : Int) * 1) * (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) = (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292 : Int) * 1 * 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH1)) = N3.frac (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292) (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292 : Int) * 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 = (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292 : Int) * 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F00LogY ^ 2) * q11EdgeS000G003082F00LogH1)) = q11EdgeS000G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 0 5 q11EdgeS000G003082F00LogH1 q11EdgeS000G003082F00LogH0 q11EdgeS000G003082F00LogH1_exact hBridge32
theorem q11EdgeS000G003082F00LogP0_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F00LogP0 := by
  have hBridge1 : q11EdgeS000G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082F00LogP1_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F00LogP1 := by
  have hBridge1 : q11EdgeS000G003082F00LogP1 = N3.frac (235989580710320331129) (319358089743822229920121) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (235989580710320331129 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 1 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP0 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235989580710320331129 : Int) * 319358089743822229920121 = (235989580710320331129 : Int) * 319358089743822229920121 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP0 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 0 q11EdgeS000G003082F00LogP0 q11EdgeS000G003082F00LogP1 q11EdgeS000G003082F00LogP0_exact hBridge19
theorem q11EdgeS000G003082F00LogP2_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F00LogP2 := by
  have hBridge1 : q11EdgeS000G003082F00LogP2 = N3.frac (55691082203832793721742244455212206414641) (101989589484823213359288440140879348186040654641) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP1 = N3.frac (235989580710320331129) (319358089743822229920121) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101989589484823213359288440140879348186040654641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (235989580710320331129 : Int) * (235989580710320331129 : Int) * (101989589484823213359288440140879348186040654641 : Int) = (55691082203832793721742244455212206414641 : Int) * 319358089743822229920121 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP1 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (55691082203832793721742244455212206414641) (101989589484823213359288440140879348186040654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101989589484823213359288440140879348186040654641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101989589484823213359288440140879348186040654641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55691082203832793721742244455212206414641 : Int) * 101989589484823213359288440140879348186040654641 = (55691082203832793721742244455212206414641 : Int) * 101989589484823213359288440140879348186040654641 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP1 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 1 q11EdgeS000G003082F00LogP1 q11EdgeS000G003082F00LogP2 q11EdgeS000G003082F00LogP1_exact hBridge19
theorem q11EdgeS000G003082F00LogP3_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F00LogP3 := by
  have hBridge1 : q11EdgeS000G003082F00LogP3 = N3.frac (13142515138586483332579458246619960770878434111190492993659689) (32571200471629759800500553941395644715143349561132654200975727977931561) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP2 = N3.frac (55691082203832793721742244455212206414641) (101989589484823213359288440140879348186040654641) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (101989589484823213359288440140879348186040654641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32571200471629759800500553941395644715143349561132654200975727977931561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55691082203832793721742244455212206414641 : Int) * (235989580710320331129 : Int) * (32571200471629759800500553941395644715143349561132654200975727977931561 : Int) = (13142515138586483332579458246619960770878434111190492993659689 : Int) * 101989589484823213359288440140879348186040654641 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP2 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (13142515138586483332579458246619960770878434111190492993659689) (32571200471629759800500553941395644715143349561132654200975727977931561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32571200471629759800500553941395644715143349561132654200975727977931561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32571200471629759800500553941395644715143349561132654200975727977931561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13142515138586483332579458246619960770878434111190492993659689 : Int) * 32571200471629759800500553941395644715143349561132654200975727977931561 = (13142515138586483332579458246619960770878434111190492993659689 : Int) * 32571200471629759800500553941395644715143349561132654200975727977931561 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP2 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 2 q11EdgeS000G003082F00LogP2 q11EdgeS000G003082F00LogP3 q11EdgeS000G003082F00LogP2_exact hBridge19
theorem q11EdgeS000G003082F00LogP4_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F00LogP4 := by
  have hBridge1 : q11EdgeS000G003082F00LogP4 = N3.frac (3101496637034061700441072834048861177378598176748877159632532457693724788019158881) (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP3 = N3.frac (13142515138586483332579458246619960770878434111190492993659689) (32571200471629759800500553941395644715143349561132654200975727977931561) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (32571200471629759800500553941395644715143349561132654200975727977931561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13142515138586483332579458246619960770878434111190492993659689 : Int) * (235989580710320331129 : Int) * (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 : Int) = (3101496637034061700441072834048861177378598176748877159632532457693724788019158881 : Int) * 32571200471629759800500553941395644715143349561132654200975727977931561 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP3 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (3101496637034061700441072834048861177378598176748877159632532457693724788019158881) (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3101496637034061700441072834048861177378598176748877159632532457693724788019158881 : Int) * 10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 = (3101496637034061700441072834048861177378598176748877159632532457693724788019158881 : Int) * 10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP3 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 3 q11EdgeS000G003082F00LogP3 q11EdgeS000G003082F00LogP4 q11EdgeS000G003082F00LogP3_exact hBridge19
theorem q11EdgeS000G003082F00LogP5_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F00LogP5 := by
  have hBridge1 : q11EdgeS000G003082F00LogP5 = N3.frac (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649) (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP4 = N3.frac (3101496637034061700441072834048861177378598176748877159632532457693724788019158881) (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3101496637034061700441072834048861177378598176748877159632532457693724788019158881 : Int) * (235989580710320331129 : Int) * (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 : Int) = (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649 : Int) * 10401876363282761771399822896864894654971143492923211457151706976410976369245633315251834838881 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP4 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649) (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649 : Int) * 3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 = (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649 : Int) * 3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP4 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 4 q11EdgeS000G003082F00LogP4 q11EdgeS000G003082F00LogP5 q11EdgeS000G003082F00LogP4_exact hBridge19
theorem q11EdgeS000G003082F00LogP6_exact : (q11EdgeS000G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F00LogP6 := by
  have hBridge1 : q11EdgeS000G003082F00LogP6 = N3.frac (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721) (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721) := rfl
  have hBridge2 : q11EdgeS000G003082F00LogP5 = N3.frac (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649) (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601) := rfl
  have hBridge3 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hInt4 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge8 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge10 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge9.trans hBridge8
  have hInt11 : (3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731920890948136784594689224365720109561474422000651947479372381736635328670077111371624248347981106649 : Int) * (235989580710320331129 : Int) * (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 : Int) = (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721 : Int) * 3321923365129399437846884794619919609411358233841787453110566916823496415421192465034418536802599916268154809535024601 * 319358089743822229920121 := rfl
  have hBridge15 : (q11EdgeS000G003082F00LogP5 * (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721) (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721 : Int) * 1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 = (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721 : Int) * 1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 := rfl
  have hBridge19 : (q11EdgeS000G003082F00LogP5 * (q11EdgeS000G003082F00LogY ^ 2)) = q11EdgeS000G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00LogY ^ 2) 5 q11EdgeS000G003082F00LogP5 q11EdgeS000G003082F00LogP6 q11EdgeS000G003082F00LogP5_exact hBridge19
def q11EdgeS000G003082F00LogPositive : QI := ⟨((2346162320025 : Rat) / 1099511627776), ((2346162320027 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082F00LogPositive_exact : logPos q11EdgeS000G003082F00LogArgument q11EdgeS000G003082F00LogK = q11EdgeS000G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082F00LogArgument q11EdgeS000G003082F00LogK q11EdgeS000G003082F00LogDown q11EdgeS000G003082F00LogUp q11EdgeS000G003082F00LogY q11EdgeS000G003082F00LogH0 q11EdgeS000G003082F00LogP6 q11EdgeS000G003082F00LogPositive
    q11EdgeS000G003082F00LogDown_exact q11EdgeS000G003082F00LogUp_exact q11EdgeS000G003082F00LogY_exact q11EdgeS000G003082F00LogH0_exact q11EdgeS000G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00LogDown = N3.frac (290239859317) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G003082F00LogUp = N3.frac (1160959437269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F00LogY = N3.frac (15361952373) (565117766261) := rfl
  have hBridge7 : q11EdgeS000G003082F00LogH0 = N3.frac (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292) (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385) := rfl
  have hBridge8 : q11EdgeS000G003082F00LogP6 = N3.frac (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721) (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (290239859317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290239859316 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (565117766261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565117766260 rfl
  have hInt15 : (0 : Int) * 565117766261 ≤ (15361952373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15361952373 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15361952373 : Int) * (1279255659574174225119941152374869613025906700037436538097916244265386346369770833496678335797764509982126629942410645292 : Int) * (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) = (19651864515269165907096716195345482837388919141116697415270189354947899425376900991100485648226159362215112370430308065783900677916 : Int) * 565117766261 * 1278940495574818783571050645928669049623372920029088169447568262977046119937159099038251136669000967763239601670984471385 := rfl
  have hBridge21 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0) = N3.frac (19651864515269165907096716195345482837388919141116697415270189354947899425376900991100485648226159362215112370430308065783900677916) (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19651864515269165907096716195345482837388919141116697415270189354947899425376900991100485648226159362215112370430308065783900677916 : Int) * (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) = (39303729030538331814193432390690965674777838282233394830540378709895798850753801982200971296452318724430224740860616131567801355832 : Int) * 1 * 722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) = N3.frac (39303729030538331814193432390690965674777838282233394830540378709895798850753801982200971296452318724430224740860616131567801355832) (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (599523887828212794454965951509463086966022501599660847073721225419398252495573498941653398985673552162017421841499147319784219859385429435093354218330181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15361952373 : Int) * (172725704167974891197564399887477050959272816248917283228806121017054748918277654811451751228911702667136388313553543576721 : Int) * (599523887828212794454965951509463086966022501599660847073721225419398252495573498941653398985673552162017421841499147319784219859385429435093354218330181 : Int) = (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 565117766261 * 1060883100163094687262757614549819956586747076237769279714457682461047946196120801101244921573123269374320552744401744845330812789831999896721 := rfl
  have hBridge31 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) = N3.frac (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933) (599523887828212794454965951509463086966022501599660847073721225419398252495573498941653398985673552162017421841499147319784219859385429435093354218330181) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (565117766261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15361952373 : Int) * (15361952373 : Int) * (319358089743822229920121 : Int) = (235989580710320331129 : Int) * 565117766261 * 565117766261 := rfl
  have hBridge36 : (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) = N3.frac (235989580710320331129) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082F00LogY ^ 2) = (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogY) := pow_two q11EdgeS000G003082F00LogY
  have hBridge38 : (q11EdgeS000G003082F00LogY ^ 2) = N3.frac (235989580710320331129) (319358089743822229920121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 319358089743822229920121 - (235989580710320331129 : Int) * 1) * (319358089743822229920121 : Int) = (319122100163111909588992 : Int) * 1 * 319358089743822229920121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2)) = N3.frac (319122100163111909588992) (319358089743822229920121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (599523887828212794454965951509463086966022501599660847073721225419398252495573498941653398985673552162017421841499147319784219859385429435093354218330181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (319358089743822229920121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (599080869800932219140998298164946363587857897703246363931638019048160019981991726373167775425295258213787366363419951389827488676292231485678182687834112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (319122100163111909588992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 319358089743822229920121 * (599080869800932219140998298164946363587857897703246363931638019048160019981991726373167775425295258213787366363419951389827488676292231485678182687834112 : Int) = (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 599523887828212794454965951509463086966022501599660847073721225419398252495573498941653398985673552162017421841499147319784219859385429435093354218330181 * (319122100163111909588992 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))) = N3.frac (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933) (599080869800932219140998298164946363587857897703246363931638019048160019981991726373167775425295258213787366363419951389827488676292231485678182687834112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (599080869800932219140998298164946363587857897703246363931638019048160019981991726373167775425295258213787366363419951389827488676292231485678182687834112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * (299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 : Int) = (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 1 * 599080869800932219140998298164946363587857897703246363931638019048160019981991726373167775425295258213787366363419951389827488676292231485678182687834112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2)))) = N3.frac (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933) (299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G003082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G003082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G003082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160959437269 : Int) * 274877906944 - (290239859317 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160959437268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (290239859317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1160959437268 : Int) = (1 : Int) * 1099511627776 * (290239859317 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) / q11EdgeS000G003082F00LogDown) = N3.frac (1) (1160959437268) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((39303729030538331814193432390690965674777838282233394830540378709895798850753801982200971296452318724430224740860616131567801355832 : Int) * 299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 - (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485) * (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) = (6271344276233631436569252704091131920670054199306903256991919522410473825862593327439546125753596122138868274130944784217071482096878492101241421430161467 : Int) * 722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 * 299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) = N3.frac (6271344276233631436569252704091131920670054199306903256991919522410473825862593327439546125753596122138868274130944784217071482096878492101241421430161467) (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6271344276233631436569252704091131920670054199306903256991919522410473825862593327439546125753596122138868274130944784217071482096878492101241421430161467 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) * (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Int) = (23467914716530803299904349779840995711897128134902103765765932437705566086598732142334658326224652374618879079320099343892522473147664259491829618288916790702499660160331 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogK : Rat) * L2.lo)) = N3.frac (23467914716530803299904349779840995711897128134902103765765932437705566086598732142334658326224652374618879079320099343892522473147664259491829618288916790702499660160331) (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((39303729030538331814193432390690965674777838282233394830540378709895798850753801982200971296452318724430224740860616131567801355832 : Int) * 299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 + (2653404041021317870436841244671749015966842965929447817777471292714869373616054602403656097365985796994886269568043326810968073508933 : Int) * 722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485) * (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) = (6271344276233631438612373815677546680906421957704149999286388606176148645551246222829995543437958165989683469102753847903133909664271853745686838032039877 : Int) * 722751996039977946171537345812110667263886267903435293462831243131904129214864447738667755750330055024809233205242147525909072941485 * 299540434900466109570499149082473181793928948851623181965819009524080009990995863186583887712647629106893683181709975694913744338146115742839091343917056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) = N3.frac (6271344276233631438612373815677546680906421957704149999286388606176148645551246222829995543437958165989683469102753847903133909664271853745686838032039877) (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160959437268 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6271344276233631438612373815677546680906421957704149999286388606176148645551246222829995543437958165989683469102753847903133909664271853745686838032039877 : Int) * 1160959437268 + (1 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) * (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) = (6271344276332965716567907472873322722708203009756346137606668576463349374537439914003921974161499899287519741983951803911305182604578630736194249125625797 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 * 1160959437268 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) / q11EdgeS000G003082F00LogDown)) = N3.frac (6271344276332965716567907472873322722708203009756346137606668576463349374537439914003921974161499899287519741983951803911305182604578630736194249125625797) (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6271344276332965716567907472873322722708203009756346137606668576463349374537439914003921974161499899287519741983951803911305182604578630736194249125625797 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560) * (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Int) = (23467914716540276555094686385970854602296305240580633448458149023816301057058228406083274378847209442406922660153640740158763156186621393792307428424378892990076254560949 : Int) * 115323067436679452184642172396752174990662645307874925056840318666770803846533407326834796769369337206154068024958340642541791570186254560993050167408066560 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) / q11EdgeS000G003082F00LogDown)) + ((q11EdgeS000G003082F00LogK : Rat) * L2.hi)) = N3.frac (23467914716540276555094686385970854602296305240580633448458149023816301057058228406083274378847209442406922660153640740158763156186621393792307428424378892990076254560949) (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346162320025 : Int) * 10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 ≤ (23467914716530803299904349779840995711897128134902103765765932437705566086598732142334658326224652374618879079320099343892522473147664259491829618288916790702499660160331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3739499692809878570666928343750198748623219254336891571069319365534177107529689764541568104480066880948206135784868834637605441664210985724969198723303894972354952953856 rfl
  have hInt114 : (23467914716530803299904349779840995711897128134902103765765932437705566086598732142334658326224652374618879079320099343892522473147664259491829618288916790702499660160331 : Int) * 1099511627776 < ((2346162320025 : Int)+1) * 10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7258565057544836031292507347773560615568088319732601251276444667475428667019165762080707893575327978952656369647101822953431504650243527919540132732696105027645047046143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogK : Rat) * L2.lo))) = N3.frac (2346162320025) 1099511627776 := root129_rdn_cert (2346162320025 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346162320027 : Int)-1) * 10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 < (23467914716540276555094686385970854602296305240580633448458149023816301057058228406083274378847209442406922660153640740158763156186621393792307428424378892990076254560949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3157389177119606479908020872210837259944456071519231348883435690172582964211889924190687445510045333762279137727040261404401651556356588690267015439658466674379193319423 rfl
  have hInt118 : (23467914716540276555094686385970854602296305240580633448458149023816301057058228406083274378847209442406922660153640740158763156186621393792307428424378892990076254560949 : Int) * 1099511627776 ≤ (2346162320027 : Int) * 10998064750354714601959435691523759364191307574069492822345764033009605774548855526622275998055394859900862505431970657591036946314454513644509331456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7840675573235108122051414819312922104246851502550261473462328342837022810336965602431588552545349526138583367704930396186635294758097924954242316016341533325620806680576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) / q11EdgeS000G003082F00LogDown)) + ((q11EdgeS000G003082F00LogK : Rat) * L2.hi))) = N3.frac (2346162320027) 1099511627776 := root129_rup_cert (2346162320027 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082F00LogPositive.lo = N3.frac (2346162320025) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G003082F00LogPositive.hi = N3.frac (2346162320027) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346162320025 : Int) * 1099511627776 = (2346162320025 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogK : Rat) * L2.lo))) = q11EdgeS000G003082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346162320027 : Int) * 1099511627776 = (2346162320027 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F00LogY * q11EdgeS000G003082F00LogP6) / ((1 : Rat) - (q11EdgeS000G003082F00LogY ^ 2))))) + ((q11EdgeS000G003082F00LogUp - q11EdgeS000G003082F00LogDown) / q11EdgeS000G003082F00LogDown)) + ((q11EdgeS000G003082F00LogK : Rat) * L2.hi))) = q11EdgeS000G003082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082F00LogValue : QI := ⟨((2346162320025 : Rat) / 1099511627776), ((2346162320027 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082F00LogValue_exact : logI q11EdgeS000G003082F00LogArgument = q11EdgeS000G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082F00LogArgument q11EdgeS000G003082F00LogK q11EdgeS000G003082F00LogPositive q11EdgeS000G003082F00LogValue q11EdgeS000G003082F00LogK_exact q11EdgeS000G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00LogArgument = N3.frac (211180335098827521767975522414561849689996441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (211180335098827521767975522414561849689996441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211180335098827521767975522414561849689996440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F00LogPositive.lo = N3.frac (2346162320025) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082F00LogPositive.hi = N3.frac (2346162320027) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082F00LogValue.lo = N3.frac (2346162320025) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082F00LogValue.hi = N3.frac (2346162320027) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346162320025 : Int) * 1099511627776 = (2346162320025 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082F00LogPositive.lo = q11EdgeS000G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346162320027 : Int) * 1099511627776 = (2346162320027 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082F00LogPositive.hi = q11EdgeS000G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082F00AtanMagnitude : Rat := ((14532012603985358238021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082F00AtanReduced : Rat := ((30737215850000000000 : Rat) / 14532012603985358238021)
def q11EdgeS000G003082F00AtanRatio : Rat := ((30737215850000000000 : Rat) / 14532012603985358238021)
def q11EdgeS000G003082F00AtanDown : Rat := ((1162809555 : Rat) / 549755813888)
def q11EdgeS000G003082F00AtanUp : Rat := ((2325619111 : Rat) / 1099511627776)
def q11EdgeS000G003082F00AtanIndex : Nat := 0
theorem q11EdgeS000G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082F00AtanArgument = q11EdgeS000G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082F00AtanArgument = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (14532012603985358238021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532012603985358238021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082F00AtanMagnitude = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532012603985358238021 : Int) * 30737215850000000000 = (14532012603985358238021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082F00AtanArgument = q11EdgeS000G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082F00AtanMagnitude = q11EdgeS000G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G003082F00AtanMagnitude = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (14532012603985358238021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14501275388135358238020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (14532012603985358238021 : Int) = (30737215850000000000 : Int) * 1 * (14532012603985358238021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082F00AtanMagnitude) = N3.frac (30737215850000000000) (14532012603985358238021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082F00AtanReduced = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hInt14 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 14532012603985358238021 = (30737215850000000000 : Int) * 14532012603985358238021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082F00AtanMagnitude) = q11EdgeS000G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082F00AtanIndex_exact : atIdx q11EdgeS000G003082F00AtanReduced = q11EdgeS000G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G003082F00AtanReduced = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532012603985358238021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532012603985358238020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 14532012603985358238021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14286114877185358238020 rfl
  have hBridge13 : q11EdgeS000G003082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082F00AtanIndex]
theorem q11EdgeS000G003082F00AtanRatio_exact : (q11EdgeS000G003082F00AtanReduced - (q11EdgeS000G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082F00AtanReduced * ((q11EdgeS000G003082F00AtanIndex : Rat) / 4)) = q11EdgeS000G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G003082F00AtanReduced = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 14532012603985358238021) * (14532012603985358238021 : Int) = (30737215850000000000 : Int) * 14532012603985358238021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082F00AtanReduced - ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (14532012603985358238021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532012603985358238021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082F00AtanReduced * ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082F00AtanReduced * ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (14532012603985358238021 : Int) = (30737215850000000000 : Int) * 14532012603985358238021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F00AtanReduced - ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F00AtanReduced * ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (14532012603985358238021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082F00AtanRatio = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hInt35 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532012603985358238021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 14532012603985358238021 = (30737215850000000000 : Int) * 14532012603985358238021 := rfl
  have hBridge38 : ((q11EdgeS000G003082F00AtanReduced - ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F00AtanReduced * ((q11EdgeS000G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082F00AtanDown_exact : rdn q11EdgeS000G003082F00AtanRatio = q11EdgeS000G003082F00AtanDown := by
  have hBridge1 : q11EdgeS000G003082F00AtanRatio = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hInt2 : 0 < (14532012603985358238021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2325619110 : Int) * 14532012603985358238021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13946556171062433818690 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((2325619110 : Int)+1) * 14532012603985358238021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585456432922924419330 rfl
  have hBridge5 : (rdn q11EdgeS000G003082F00AtanRatio) = N3.frac (2325619110) 1099511627776 := root129_rdn_cert (2325619110 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2325619110 : Int) * 549755813888 = (1162809555 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082F00AtanRatio) = q11EdgeS000G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082F00AtanUp_exact : rup q11EdgeS000G003082F00AtanRatio = q11EdgeS000G003082F00AtanUp := by
  have hBridge1 : q11EdgeS000G003082F00AtanRatio = N3.frac (30737215850000000000) (14532012603985358238021) := rfl
  have hInt2 : 0 < (14532012603985358238021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2325619111 : Int)-1) * 14532012603985358238021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13946556171062433818689 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (2325619111 : Int) * 14532012603985358238021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585456432922924419331 rfl
  have hBridge5 : (rup q11EdgeS000G003082F00AtanRatio) = N3.frac (2325619111) 1099511627776 := root129_rup_cert (2325619111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F00AtanUp = N3.frac (2325619111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2325619111 : Int) * 1099511627776 = (2325619111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082F00AtanRatio) = q11EdgeS000G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082F00AtanH0 : Rat := ((194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS000G003082F00AtanH1 : Rat := ((642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597 : Rat) / (231 * 2 ^ 312))
def q11EdgeS000G003082F00AtanH2 : Rat := ((2125731081872950702308330894873863371281460604446374332925072178046034293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G003082F00AtanH3 : Rat := ((1004778879407009572130871984732669735966833930871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G003082F00AtanH4 : Rat := ((3324533834805679436759759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F00AtanP1 : Rat := ((1352126061199298025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G003082F00AtanP2 : Rat := ((1828244885374327828056378752768900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G003082F00AtanP3 : Rat := ((2472017555768951991544011610739682319460493300983765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G003082F00AtanP4 : Rat := ((3342479360897389099054589215602250165600947927571961819890248171125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G003082F00AtanP5 : Rat := ((4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G003082F00AtanP6 : Rat := ((6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G003082F00AtanH6_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 6 0 = q11EdgeS000G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082F00AtanH5_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 5 1 = q11EdgeS000G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1352126061199298025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH6)) = q11EdgeS000G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 5 0 q11EdgeS000G003082F00AtanH6 q11EdgeS000G003082F00AtanH5 q11EdgeS000G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e22b73337fbc1cb : q11EdgeS000G003082F00AtanH4 = N3.frac (3324533834805679436759759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanH4_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 4 2 = q11EdgeS000G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH4 = N3.frac (3324533834805679436759759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e22b73337fbc1cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1352126061199298025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1352126061199298025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH5) = N3.frac (-1352126061199298025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1352126061199298025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324533834805679436759759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH5)) = N3.frac (3324533834805679436759759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324533834805679436759759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324533834805679436759759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH5)) = q11EdgeS000G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 4 1 q11EdgeS000G003082F00AtanH5 q11EdgeS000G003082F00AtanH4 q11EdgeS000G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_407bee0b96c67ddc : q11EdgeS000G003082F00AtanH3 = N3.frac (1004778879407009572130871984732669735966833930871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanH3_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 3 3 = q11EdgeS000G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH3 = N3.frac (1004778879407009572130871984732669735966833930871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_407bee0b96c67ddc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH4 = N3.frac (3324533834805679436759759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e22b73337fbc1cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1352126061199298025 : Int) * (3324533834805679436759759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-499465426597733451619679967834292374241775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH4) = N3.frac (-499465426597733451619679967834292374241775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-499465426597733451619679967834292374241775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004778879407009572130871984732669735966833930871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH4)) = N3.frac (1004778879407009572130871984732669735966833930871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004778879407009572130871984732669735966833930871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004778879407009572130871984732669735966833930871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH4)) = q11EdgeS000G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 3 2 q11EdgeS000G003082F00AtanH4 q11EdgeS000G003082F00AtanH3 q11EdgeS000G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ee7f288e402e7e4 : q11EdgeS000G003082F00AtanH2 = N3.frac (2125731081872950702308330894873863371281460604446374332925072178046034293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanH2_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 2 4 = q11EdgeS000G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH2 = N3.frac (2125731081872950702308330894873863371281460604446374332925072178046034293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ee7f288e402e7e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH3 = N3.frac (1004778879407009572130871984732669735966833930871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_407bee0b96c67ddc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1352126061199298025 : Int) * (1004778879407009572130871984732669735966833930871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1358587708588844314782141492093614696191796420945212997056576829775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH3) = N3.frac (-1358587708588844314782141492093614696191796420945212997056576829775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1358587708588844314782141492093614696191796420945212997056576829775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125731081872950702308330894873863371281460604446374332925072178046034293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH3)) = N3.frac (2125731081872950702308330894873863371281460604446374332925072178046034293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125731081872950702308330894873863371281460604446374332925072178046034293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125731081872950702308330894873863371281460604446374332925072178046034293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH3)) = q11EdgeS000G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 2 3 q11EdgeS000G003082F00AtanH3 q11EdgeS000G003082F00AtanH2 q11EdgeS000G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_55a94ae010855aec : q11EdgeS000G003082F00AtanH1 = N3.frac (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanH1_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 1 5 = q11EdgeS000G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH1 = N3.frac (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a94ae010855aec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH2 = N3.frac (2125731081872950702308330894873863371281460604446374332925072178046034293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0ee7f288e402e7e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1352126061199298025 : Int) * (2125731081872950702308330894873863371281460604446374332925072178046034293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-574851278980359068371547887252563052091565088686598406018189815040946876666406573335434265 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH2) = N3.frac (-574851278980359068371547887252563052091565088686598406018189815040946876666406573335434265) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-574851278980359068371547887252563052091565088686598406018189815040946876666406573335434265 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH2)) = N3.frac (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH2)) = q11EdgeS000G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 1 4 q11EdgeS000G003082F00AtanH2 q11EdgeS000G003082F00AtanH1 q11EdgeS000G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34e9f4b816f95183 : q11EdgeS000G003082F00AtanH0 = N3.frac (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanH0_exact : hsum (-q11EdgeS000G003082F00AtanDown ^ 2) 0 6 = q11EdgeS000G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge8 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (-1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F00AtanH0 = N3.frac (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34e9f4b816f95183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F00AtanH1 = N3.frac (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_55a94ae010855aec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1352126061199298025 : Int) * (642463126094249294643172507915148839281188444919820906165415554033331904054328291216874058908597 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-289563712050535081894603697316942960949260478225978726468078512485233124452577558350483313048770355753544679206975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH1) = N3.frac (-289563712050535081894603697316942960949260478225978726468078512485233124452577558350483313048770355753544679206975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-289563712050535081894603697316942960949260478225978726468078512485233124452577558350483313048770355753544679206975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH1)) = N3.frac (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F00AtanDown ^ 2)) * q11EdgeS000G003082F00AtanH1)) = q11EdgeS000G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F00AtanDown ^ 2) 0 5 q11EdgeS000G003082F00AtanH1 q11EdgeS000G003082F00AtanH0 q11EdgeS000G003082F00AtanH1_exact hBridge33
theorem q11EdgeS000G003082F00AtanP0_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3fe920b072bc10ba : q11EdgeS000G003082F00AtanP1 = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP1_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP1 = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fe920b072bc10ba
  have hBridge2 : q11EdgeS000G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP0 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1352126061199298025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1352126061199298025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP0 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 0 q11EdgeS000G003082F00AtanP0 q11EdgeS000G003082F00AtanP1 q11EdgeS000G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0bbc8bdbd577195 : q11EdgeS000G003082F00AtanP2 = N3.frac (1828244885374327828056378752768900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP2_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP2 = N3.frac (1828244885374327828056378752768900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0bbc8bdbd577195
  have hBridge2 : q11EdgeS000G003082F00AtanP1 = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3fe920b072bc10ba
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1352126061199298025 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1828244885374327828056378752768900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP1 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (1828244885374327828056378752768900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1828244885374327828056378752768900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1828244885374327828056378752768900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP1 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 1 q11EdgeS000G003082F00AtanP1 q11EdgeS000G003082F00AtanP2 q11EdgeS000G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3535b9fe40de7d84 : q11EdgeS000G003082F00AtanP3 = N3.frac (2472017555768951991544011610739682319460493300983765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP3_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP3 = N3.frac (2472017555768951991544011610739682319460493300983765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3535b9fe40de7d84
  have hBridge2 : q11EdgeS000G003082F00AtanP2 = N3.frac (1828244885374327828056378752768900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0bbc8bdbd577195
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1828244885374327828056378752768900625 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2472017555768951991544011610739682319460493300983765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP2 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (2472017555768951991544011610739682319460493300983765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2472017555768951991544011610739682319460493300983765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2472017555768951991544011610739682319460493300983765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP2 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 2 q11EdgeS000G003082F00AtanP2 q11EdgeS000G003082F00AtanP3 q11EdgeS000G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0693ad5d7c40d53b : q11EdgeS000G003082F00AtanP4 = N3.frac (3342479360897389099054589215602250165600947927571961819890248171125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP4_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP4 = N3.frac (3342479360897389099054589215602250165600947927571961819890248171125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0693ad5d7c40d53b
  have hBridge2 : q11EdgeS000G003082F00AtanP3 = N3.frac (2472017555768951991544011610739682319460493300983765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3535b9fe40de7d84
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2472017555768951991544011610739682319460493300983765625 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3342479360897389099054589215602250165600947927571961819890248171125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP3 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (3342479360897389099054589215602250165600947927571961819890248171125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3342479360897389099054589215602250165600947927571961819890248171125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3342479360897389099054589215602250165600947927571961819890248171125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP3 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 3 q11EdgeS000G003082F00AtanP3 q11EdgeS000G003082F00AtanP4 q11EdgeS000G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99bba3013669a9fe : q11EdgeS000G003082F00AtanP5 = N3.frac (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP5_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP5 = N3.frac (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_99bba3013669a9fe
  have hBridge2 : q11EdgeS000G003082F00AtanP4 = N3.frac (3342479360897389099054589215602250165600947927571961819890248171125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0693ad5d7c40d53b
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3342479360897389099054589215602250165600947927571961819890248171125390625 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP4 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP4 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 4 q11EdgeS000G003082F00AtanP4 q11EdgeS000G003082F00AtanP5 q11EdgeS000G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_48d624e8a32fce13 : q11EdgeS000G003082F00AtanP6 = N3.frac (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanP6_exact : (q11EdgeS000G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G003082F00AtanP6 = N3.frac (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48d624e8a32fce13
  have hBridge2 : q11EdgeS000G003082F00AtanP5 = N3.frac (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_99bba3013669a9fe
  have hBridge3 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1162809555 : Int) * (1162809555 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1352126061199298025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F00AtanDown ^ 2) = (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanDown) := pow_two q11EdgeS000G003082F00AtanDown
  have hBridge10 : (q11EdgeS000G003082F00AtanDown ^ 2) = N3.frac (1352126061199298025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4519453452890133682919132415163459257006435062734181889663527748015760540132730503916015625 : Int) * (1352126061199298025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F00AtanP5 * (q11EdgeS000G003082F00AtanDown ^ 2)) = N3.frac (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F00AtanP5 * (q11EdgeS000G003082F00AtanDown ^ 2)) = q11EdgeS000G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F00AtanDown ^ 2) 5 q11EdgeS000G003082F00AtanP5 q11EdgeS000G003082F00AtanP6 q11EdgeS000G003082F00AtanP5_exact hBridge19
def q11EdgeS000G003082F00AtanSeries : QI := ⟨((887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Rat) / (1001 * 2 ^ 507)), ((887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G003082F00AtanShifted : QI := ⟨((887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Rat) / (1001 * 2 ^ 507)), ((887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS000G003082F00AtanPositive : QI := ⟨((62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Rat) / (95462799072265625 * 2 ^ 507)), ((62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G003082F00AtanValue : QI := ⟨((1724783210535 : Rat) / 1099511627776), ((1724783210537 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3b2e0aaf6837d21 : q11EdgeS000G003082F00AtanSeries.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52571596290f02cf : q11EdgeS000G003082F00AtanSeries.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanSeries_exact : atser q11EdgeS000G003082F00AtanRatio = q11EdgeS000G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082F00AtanRatio q11EdgeS000G003082F00AtanDown q11EdgeS000G003082F00AtanUp q11EdgeS000G003082F00AtanH0 q11EdgeS000G003082F00AtanP6 q11EdgeS000G003082F00AtanSeries
    q11EdgeS000G003082F00AtanDown_exact q11EdgeS000G003082F00AtanUp_exact q11EdgeS000G003082F00AtanH0_exact q11EdgeS000G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00AtanDown = N3.frac (1162809555) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082F00AtanUp = N3.frac (2325619111) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F00AtanH0 = N3.frac (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_34e9f4b816f95183
  have hBridge7 : q11EdgeS000G003082F00AtanP6 = N3.frac (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_48d624e8a32fce13
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1162809555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1162809555 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1162809555 : Int) * (194172796972119943023029215009810411888472005864375495200922721817610431656813801315491153620759815507539309191552782273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (225785983640256138353233956257556965682400842769111859927489585746124377198217569025524682948192359832203883266036900513879018515 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) = N3.frac (225785983640256138353233956257556965682400842769111859927489585746124377198217569025524682948192359832203883266036900513879018515) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1162809555 : Int) * (6110870796029903669689303679044144161365655175116407168821955939889459859761140057955893709133419804931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) = N3.frac (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat)) = N3.frac (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((225785983640256138353233956257556965682400842769111859927489585746124377198217569025524682948192359832203883266036900513879018515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) - ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat))) = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((225785983640256138353233956257556965682400842769111859927489585746124377198217569025524682948192359832203883266036900513879018515 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7105778950994028052844286199289184097633445686460556493176668460692469568719213677084366973544731319000747840576171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (887115142321823695193853738873414676537891119866446117706670762822524091335950009807552304599530328823140471997471866341490829879427974673889830128992455 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) + ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat))) = N3.frac (887115142321823695193853738873414676537891119866446117706670762822524091335950009807552304599530328823140471997471866341490829879427974673889830128992455) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2325619111 : Int) * 549755813888 - (1162809555 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G003082F00AtanUp - q11EdgeS000G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((887115142321823695193853738873414676537891119866446117706670762822524091335950009807552304599530328823140471997471866341490829879427974673889830128992455 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) + ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F00AtanUp - q11EdgeS000G003082F00AtanDown)) = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082F00AtanSeries.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3b2e0aaf6837d21
  have hBridge52 : q11EdgeS000G003082F00AtanSeries.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52571596290f02cf
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) - ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat))) = q11EdgeS000G003082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanH0) + ((q11EdgeS000G003082F00AtanDown * q11EdgeS000G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F00AtanUp - q11EdgeS000G003082F00AtanDown)) = q11EdgeS000G003082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4fbef1bd4ca6507d : q11EdgeS000G003082F00AtanShifted.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b571224f01535cc : q11EdgeS000G003082F00AtanShifted.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanShifted_exact : atanS q11EdgeS000G003082F00AtanReduced = q11EdgeS000G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082F00AtanReduced q11EdgeS000G003082F00AtanRatio q11EdgeS000G003082F00AtanIndex q11EdgeS000G003082F00AtanSeries q11EdgeS000G003082F00AtanShifted
    q11EdgeS000G003082F00AtanIndex_exact q11EdgeS000G003082F00AtanRatio_exact q11EdgeS000G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00AtanSeries.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3b2e0aaf6837d21
  have hBridge5 : q11EdgeS000G003082F00AtanSeries.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52571596290f02cf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082F00AtanSeries.lo) = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082F00AtanSeries.hi) = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082F00AtanShifted.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbef1bd4ca6507d
  have hBridge17 : q11EdgeS000G003082F00AtanShifted.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b571224f01535cc
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082F00AtanSeries.lo) = q11EdgeS000G003082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082F00AtanSeries.hi) = q11EdgeS000G003082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a07ef4e8f9eb9ba1 : q11EdgeS000G003082F00AtanPositive.lo = N3.frac (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79f84d9a043ab742 : q11EdgeS000G003082F00AtanPositive.hi = N3.frac (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F00AtanPositive_exact : atanP q11EdgeS000G003082F00AtanMagnitude = q11EdgeS000G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082F00AtanMagnitude q11EdgeS000G003082F00AtanReduced q11EdgeS000G003082F00AtanShifted q11EdgeS000G003082F00AtanPositive
    q11EdgeS000G003082F00AtanReduced_exact q11EdgeS000G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00AtanMagnitude = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (14532012603985358238021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14501275388135358238020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082F00AtanShifted.lo = N3.frac (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4fbef1bd4ca6507d
  have hBridge24 : q11EdgeS000G003082F00AtanShifted.hi = N3.frac (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b571224f01535cc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (887115142703277589098432379451170881008467227294955241340415406622574886817517039905035872194797224473354761930453648330324817857741380881771614014685383 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F00AtanShifted.hi) = N3.frac (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (887115142321823695193853738873413582247932666786125979686596072288173055785314294881852355392587382182826889238565595348976903990804848558722381398523705 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F00AtanShifted.lo) = N3.frac (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082F00AtanPositive.lo = N3.frac (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a07ef4e8f9eb9ba1
  have hBridge46 : q11EdgeS000G003082F00AtanPositive.hi = N3.frac (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79f84d9a043ab742
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F00AtanShifted.hi) = q11EdgeS000G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F00AtanShifted.lo) = q11EdgeS000G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082F00AtanValue_exact : atanI q11EdgeS000G003082F00AtanArgument = q11EdgeS000G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082F00AtanArgument q11EdgeS000G003082F00AtanMagnitude q11EdgeS000G003082F00AtanPositive q11EdgeS000G003082F00AtanValue
    q11EdgeS000G003082F00AtanMagnitude_exact q11EdgeS000G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00AtanArgument = N3.frac (14532012603985358238021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (14532012603985358238021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532012603985358238021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F00AtanPositive.lo = N3.frac (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a07ef4e8f9eb9ba1
  have hBridge10 : q11EdgeS000G003082F00AtanPositive.hi = N3.frac (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79f84d9a043ab742
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724783210535 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37399025213191131426494703968310841398317540143899249680477325953502299627503024875802143236481855914305558375782758616070834761747239266994110784190131749133473697234944 rfl
  have hInt13 : (62744643383042629197133319402466683568370168424404129469630013963578402386664559785086926351774194367306275628387412064171322248214846123550018957989939130716664414420969 : Int) * 1099511627776 < ((1724783210535 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2599314612297613835751425017583039843978098138438492681250880338785663387646868061675314800850054013771072127289600161763961061036345674978323982862668250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G003082F00AtanPositive.lo) = N3.frac (1724783210535) 1099511627776 := root129_rdn_cert (1724783210535 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724783210537 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37399025433084330075798509103229835284207704583927585084842451972580092693527419120357802619703031859473560882040142297821637915326113058601034318794503023354471207927807 rfl
  have hInt17 : (62744643383079007475484306226466121055625816504074507428169012461990671107078414243617380097819392860227241397643961450407369226134082937687896820524435218382764381224983 : Int) * 1099511627776 ≤ (1724783210537 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2599314392404415186447619882664045958087933698410157276885754319707870321622473817119655417628878068603069621032216480013157907457471883371400448258296976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G003082F00AtanPositive.hi) = N3.frac (1724783210537) 1099511627776 := root129_rup_cert (1724783210537 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082F00AtanValue.lo = N3.frac (1724783210535) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082F00AtanValue.hi = N3.frac (1724783210537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724783210535 : Int) * 1099511627776 = (1724783210535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082F00AtanPositive.lo) = q11EdgeS000G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724783210537 : Int) * 1099511627776 = (1724783210537 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082F00AtanPositive.hi) = q11EdgeS000G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082F00 : EV := ⟨⟨((3506625991 : Rat) / 17179869184), ((56106015857 : Rat) / 274877906944)⟩, ⟨((2346162320025 : Rat) / 2199023255552), ((2346162320027 : Rat) / 2199023255552)⟩, ⟨((1724783210535 : Rat) / 1099511627776), ((1724783210537 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082F00AtU_exact : edge q11EdgeS000G003082F00U q11EdgeS000G003082Y = q11EdgeS000G003082F00 := by
  refine q11Edge082_exact q11EdgeS000G003082F00U q11EdgeS000G003082Y q11EdgeS000G003082F00LogArgument q11EdgeS000G003082F00AtanArgument q11EdgeS000G003082F00LogValue q11EdgeS000G003082F00AtanValue q11EdgeS000G003082F00
    q11EdgeS000G003082F00LogArgument_exact q11EdgeS000G003082F00AtanArgument_exact q11EdgeS000G003082F00LogValue_exact q11EdgeS000G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F00U = N3.frac (14532012603985358238021) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (14532012603985358238021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532012603985358238021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082F00LogValue.lo = N3.frac (2346162320025) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082F00LogValue.hi = N3.frac (2346162320027) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346162320025 : Int) * (2199023255552 : Int) = (2346162320025 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) = N3.frac (2346162320025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346162320027 : Int) * (2199023255552 : Int) = (2346162320027 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) = N3.frac (2346162320027) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082F00AtanValue.lo = N3.frac (1724783210535) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082F00AtanValue.hi = N3.frac (1724783210537) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346162320025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147139064473 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (147139064473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532012603985358238021 : Int) * (147139064473 : Int) * (10995195512914132082086683607040000 : Int) = (2138226739460250242532173598927933 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (2138226739460250242532173598927933) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1724783210535 : Int) * (8589996494464165689130221568 : Int) = (82835990369797326530859375 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.lo) = N3.frac (82835990369797326530859375) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2138226739460250242532173598927933 : Int) * 8589996494464165689130221568 + (82835990369797326530859375 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (2244256807133590820491673598927933 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.lo)) = N3.frac (2244256807133590820491673598927933) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346162320027 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147139064475 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (147139064475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (439807820516565283283467344281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532012603985358238021 : Int) * (147139064475 : Int) * (439807820516565283283467344281600 : Int) = (85529069579572570709605772616159 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (85529069579572570709605772616159) (439807820516565283283467344281600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1724783210537 : Int) * (8589996494464165689130221568 : Int) = (82835990369893380330390625 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.hi) = N3.frac (82835990369893380330390625) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (439807820516565283283467344281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (439807820516565283283467344281600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((85529069579572570709605772616159 : Int) * 8589996494464165689130221568 + (82835990369893380330390625 : Int) * 439807820516565283283467344281600) * (439807820516565283283467344281600 : Int) = (89770272286511111782521772616159 : Int) * 439807820516565283283467344281600 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.hi)) = N3.frac (89770272286511111782521772616159) (439807820516565283283467344281600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (224424063424 : Int) * 10995195512914132082086683607040000 ≤ (2244256807133590820491673598927933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9301542270596399319569728440107008 rfl
  have hInt80 : (2244256807133590820491673598927933 : Int) * 1099511627776 < ((224424063424 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1693653242317732762516955166932991 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.lo))) = N3.frac (224424063424) 1099511627776 := root129_rdn_cert (224424063424 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (439807820516565283283467344281600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((224424063428 : Int)-1) * 439807820516565283283467344281600 < (89770272286511111782521772616159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336294924116909021816879981789183 rfl
  have hInt84 : (89770272286511111782521772616159 : Int) * 1099511627776 ≤ (224424063428 : Int) * 439807820516565283283467344281600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103512896399656261466587362492416 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.hi))) = N3.frac (224424063428) 1099511627776 := root129_rup_cert (224424063428 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082F00.g.lo = N3.frac (3506625991) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (224424063424 : Int) * 17179869184 = (3506625991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.lo))) = q11EdgeS000G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082F00.g.hi = N3.frac (56106015857) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (224424063428 : Int) * 274877906944 = (56106015857 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F00AtanValue.hi))) = q11EdgeS000G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082F00.l.lo = N3.frac (2346162320025) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346162320025 : Int) * 2199023255552 = (2346162320025 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.lo) = q11EdgeS000G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082F00.l.hi = N3.frac (2346162320027) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346162320027 : Int) * 2199023255552 = (2346162320027 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F00LogValue.hi) = q11EdgeS000G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082F00.a.lo = N3.frac (1724783210535) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724783210535 : Int) * 1099511627776 = (1724783210535 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082F00AtanValue.lo = q11EdgeS000G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082F00.a.hi = N3.frac (1724783210537) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724783210537 : Int) * 1099511627776 = (1724783210537 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082F00AtanValue.hi = q11EdgeS000G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082F00_exact : edge (q11EdgeS000G003082X + frequencyEdge 0) q11EdgeS000G003082Y = q11EdgeS000G003082F00 := by
  rw [q11EdgeS000G003082F00U_exact]
  exact q11EdgeS000G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
