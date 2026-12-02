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
def q11EdgeS000G003082F03U : Rat := ((29532120699914674173021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082F03LogArgument : Rat := ((872147097810766994248887491766149650244266441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082F03AtanArgument : Rat := ((29532120699914674173021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082F03U_exact : q11EdgeS000G003082X + frequencyEdge 3 = q11EdgeS000G003082F03U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 2 + (7 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (29532120699914674173021 : Int) * 5000036031976438645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G003082X + frequencyEdge 3) = N3.frac (29532120699914674173021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082F03U = N3.frac (29532120699914674173021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29532120699914674173021 : Int) * 5000036031976438645000 = (29532120699914674173021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X + frequencyEdge 3) = q11EdgeS000G003082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082F03LogArgument_exact : q11EdgeS000G003082F03U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082F03LogArgument := by
  have hBridge1 : q11EdgeS000G003082F03U = N3.frac (29532120699914674173021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29532120699914674173021 : Int) * (29532120699914674173021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (872146153034328784757664991766149650244266441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082F03U * q11EdgeS000G003082F03U) = N3.frac (872146153034328784757664991766149650244266441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03U ^ 2) = (q11EdgeS000G003082F03U * q11EdgeS000G003082F03U) := pow_two q11EdgeS000G003082F03U
  have hBridge8 : (q11EdgeS000G003082F03U ^ 2) = N3.frac (872146153034328784757664991766149650244266441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((872146153034328784757664991766149650244266441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082F03U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082F03LogArgument = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 = (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082F03U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082F03AtanArgument_exact : q11EdgeS000G003082F03U / q11EdgeS000G003082Y = q11EdgeS000G003082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G003082F03U = N3.frac (29532120699914674173021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29532120699914674173021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (29532120699914674173021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082F03U / q11EdgeS000G003082Y) = N3.frac (29532120699914674173021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082F03AtanArgument = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29532120699914674173021 : Int) * 30737215850000000000 = (29532120699914674173021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082F03U / q11EdgeS000G003082Y) = q11EdgeS000G003082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082F03LogK : Int := 5
def q11EdgeS000G003082F03LogDown : Rat := ((149831570997 : Rat) / 137438953472)
def q11EdgeS000G003082F03LogUp : Rat := ((1198652567977 : Rat) / 1099511627776)
def q11EdgeS000G003082F03LogY : Rat := ((12392617525 : Rat) / 287270524469)
theorem q11EdgeS000G003082F03LogK_exact : logRed q11EdgeS000G003082F03LogArgument = q11EdgeS000G003082F03LogK := by
  have hBridge1 : q11EdgeS000G003082F03LogArgument = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11295642150176251737156797228671195656416839 : Int) * 872147097810766994248887491766149650244266441 + (394052781346730364370237731943146403084094483 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082F03LogArgument.num = (872147097810766994248887491766149650244266441 : Int) ∧ q11EdgeS000G003082F03LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (-11295642150176251737156797228671195656416839) (394052781346730364370237731943146403084094483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872147097810766994248887491766149650244266441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872147097810766994248887491766149650244266441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872147097810766994248887491766149650244266441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25000360321062689776075068417449436025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25000360321062689776075068417449436025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25000360321062689776075068417449436025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800011530274006072834402189358381952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872147097810766994248887491766149650244266441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082F03LogArgument / pow2z (5 : Int)) = N3.frac (872147097810766994248887491766149650244266441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800011530274006072834402189358381952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800011530274006072834402189358381952799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872147097810766994248887491766149650244266441 : Int) * 3 ≤ (4 : Int) * 800011530274006072834402189358381952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583604827663723308590946282135078860467200677 rfl
  have hBridge42 : (q11EdgeS000G003082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800011530274006072834402189358381952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800011530274006072834402189358381952799999999 rfl
  have hInt45 : (2 : Int) * 800011530274006072834402189358381952800000000 ≤ (872147097810766994248887491766149650244266441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016418232884288837077858096581685045132799323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G003082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G003082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872147097810766994248887491766149650244266441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G003082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G003082F03LogDown_exact : rdn (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK) = q11EdgeS000G003082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogArgument = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800011530274006072834402189358381952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872147097810766994248887491766149650244266441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK) = N3.frac (872147097810766994248887491766149650244266441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800011530274006072834402189358381952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198652567976 : Int) * 800011530274006072834402189358381952800000000 ≤ (872147097810766994248887491766149650244266441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683857741674039277663851572112847022160265216 rfl
  have hInt18 : (872147097810766994248887491766149650244266441 : Int) * 1099511627776 < ((1198652567976 : Int)+1) * 800011530274006072834402189358381952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116153788599966795170550617245534930639734783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK)) = N3.frac (1198652567976) 1099511627776 := root129_rdn_cert (1198652567976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F03LogDown = N3.frac (149831570997) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198652567976 : Int) * 137438953472 = (149831570997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK)) = q11EdgeS000G003082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F03LogUp_exact : rup (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK) = q11EdgeS000G003082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G003082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogArgument = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800011530274006072834402189358381952800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872147097810766994248887491766149650244266441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (872147097810766994248887491766149650244266441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK) = N3.frac (872147097810766994248887491766149650244266441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800011530274006072834402189358381952800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198652567977 : Int)-1) * 800011530274006072834402189358381952800000000 < (872147097810766994248887491766149650244266441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683857741674039277663851572112847022160265215 rfl
  have hInt18 : (872147097810766994248887491766149650244266441 : Int) * 1099511627776 ≤ (1198652567977 : Int) * 800011530274006072834402189358381952800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116153788599966795170550617245534930639734784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK)) = N3.frac (1198652567977) 1099511627776 := root129_rup_cert (1198652567977 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F03LogUp = N3.frac (1198652567977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198652567977 : Int) * 1099511627776 = (1198652567977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082F03LogArgument / pow2z q11EdgeS000G003082F03LogK)) = q11EdgeS000G003082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F03LogY_exact : logCoordinate q11EdgeS000G003082F03LogDown = q11EdgeS000G003082F03LogY := by
  have hBridge1 : q11EdgeS000G003082F03LogDown = N3.frac (149831570997) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((149831570997 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (12392617525 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082F03LogDown - (1 : Rat)) = N3.frac (12392617525) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((149831570997 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (287270524469 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082F03LogDown + (1 : Rat)) = N3.frac (287270524469) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12392617525 : Int) * 137438953472 * (287270524469 : Int) = (12392617525 : Int) * 137438953472 * (287270524469 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082F03LogDown - (1 : Rat)) / (q11EdgeS000G003082F03LogDown + (1 : Rat))) = N3.frac (12392617525) (287270524469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082F03LogDown = ((q11EdgeS000G003082F03LogDown - (1 : Rat)) / (q11EdgeS000G003082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082F03LogDown = N3.frac (12392617525) (287270524469) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt23 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12392617525 : Int) * 287270524469 = (12392617525 : Int) * 287270524469 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082F03LogDown = q11EdgeS000G003082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082F03LogH0 : Rat := ((2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468 : Rat) / 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093)
def q11EdgeS000G003082F03LogH1 : Rat := ((10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871 : Rat) / 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613)
def q11EdgeS000G003082F03LogH2 : Rat := ((389993518167127847165485986720173499125660756127516022824928907241651808 : Rat) / 1947375234607884460142795134923867223533487400193789222335694984541399665)
def q11EdgeS000G003082F03LogH3 : Rat := ((675194006651707034156321758567533868889237254079 : Rat) / 4719516445318072424373151422960979171638807526053)
def q11EdgeS000G003082F03LogH4 : Rat := ((909150089237726039182196 : Rat) / 8169911068640738445464139)
def q11EdgeS000G003082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F03LogP1 : Rat := ((153576969120937125625 : Rat) / 82524354228694327731961)
def q11EdgeS000G003082F03LogP2 : Rat := ((23585885444373275400745249604437031640625 : Rat) / 6810269040863019371389828893161586106260905521)
def q11EdgeS000G003082F03LogP3 : Rat := ((3622248800580474931611745531930538740758067618549365478515625 : Rat) / 562013054720890176087386763325791406503170966866894436460518033056681)
def q11EdgeS000G003082F03LogP4 : Rat := ((556293992195099138818220633319677811463316799618847458380413499779907379150390625 : Rat) / 46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441)
def q11EdgeS000G003082F03LogP5 : Rat := ((85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625 : Rat) / 3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801)
def q11EdgeS000G003082F03LogP6 : Rat := ((13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625 : Rat) / 315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761)
theorem q11EdgeS000G003082F03LogH6_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 6 0 = q11EdgeS000G003082F03LogH6 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082F03LogH5_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 5 1 = q11EdgeS000G003082F03LogH5 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 82524354228694327731961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH6)) = q11EdgeS000G003082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 5 0 q11EdgeS000G003082F03LogH6 q11EdgeS000G003082F03LogH5 q11EdgeS000G003082F03LogH6_exact hBridge32
theorem q11EdgeS000G003082F03LogH4_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 4 2 = q11EdgeS000G003082F03LogH4 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH4 = N3.frac (909150089237726039182196) (8169911068640738445464139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (907767896515637605051571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (1 : Int) * (907767896515637605051571 : Int) = (153576969120937125625 : Int) * 82524354228694327731961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH5) = N3.frac (153576969120937125625) (907767896515637605051571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (907767896515637605051571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8169911068640738445464139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 907767896515637605051571 + (153576969120937125625 : Int) * 9) * (8169911068640738445464139 : Int) = (909150089237726039182196 : Int) * 9 * 907767896515637605051571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH5)) = N3.frac (909150089237726039182196) (8169911068640738445464139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8169911068640738445464139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8169911068640738445464139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (909150089237726039182196 : Int) * 8169911068640738445464139 = (909150089237726039182196 : Int) * 8169911068640738445464139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH5)) = q11EdgeS000G003082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 4 1 q11EdgeS000G003082F03LogH5 q11EdgeS000G003082F03LogH4 q11EdgeS000G003082F03LogH5_exact hBridge32
theorem q11EdgeS000G003082F03LogH3_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 3 3 = q11EdgeS000G003082F03LogH3 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH3 = N3.frac (675194006651707034156321758567533868889237254079) (4719516445318072424373151422960979171638807526053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH4 = N3.frac (909150089237726039182196) (8169911068640738445464139) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8169911068640738445464139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (674216635045438917767593060422997024519829646579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (909150089237726039182196 : Int) * (674216635045438917767593060422997024519829646579 : Int) = (139624515181159484104099734933834909915372500 : Int) * 82524354228694327731961 * 8169911068640738445464139 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH4) = N3.frac (139624515181159484104099734933834909915372500) (674216635045438917767593060422997024519829646579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674216635045438917767593060422997024519829646579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4719516445318072424373151422960979171638807526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 674216635045438917767593060422997024519829646579 + (139624515181159484104099734933834909915372500 : Int) * 7) * (4719516445318072424373151422960979171638807526053 : Int) = (675194006651707034156321758567533868889237254079 : Int) * 7 * 674216635045438917767593060422997024519829646579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH4)) = N3.frac (675194006651707034156321758567533868889237254079) (4719516445318072424373151422960979171638807526053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4719516445318072424373151422960979171638807526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4719516445318072424373151422960979171638807526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (675194006651707034156321758567533868889237254079 : Int) * 4719516445318072424373151422960979171638807526053 = (675194006651707034156321758567533868889237254079 : Int) * 4719516445318072424373151422960979171638807526053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH4)) = q11EdgeS000G003082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 3 2 q11EdgeS000G003082F03LogH4 q11EdgeS000G003082F03LogH3 q11EdgeS000G003082F03LogH4_exact hBridge32
theorem q11EdgeS000G003082F03LogH2_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 2 4 = q11EdgeS000G003082F03LogH2 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH2 = N3.frac (389993518167127847165485986720173499125660756127516022824928907241651808) (1947375234607884460142795134923867223533487400193789222335694984541399665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH3 = N3.frac (675194006651707034156321758567533868889237254079) (4719516445318072424373151422960979171638807526053) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4719516445318072424373151422960979171638807526053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389475046921576892028559026984773444706697480038757844467138996908279933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (675194006651707034156321758567533868889237254079 : Int) * (389475046921576892028559026984773444706697480038757844467138996908279933 : Int) = (103694249110191027385391947080010883792655217751635671557982066674375 : Int) * 82524354228694327731961 * 4719516445318072424373151422960979171638807526053 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH3) = N3.frac (103694249110191027385391947080010883792655217751635671557982066674375) (389475046921576892028559026984773444706697480038757844467138996908279933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389475046921576892028559026984773444706697480038757844467138996908279933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1947375234607884460142795134923867223533487400193789222335694984541399665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 389475046921576892028559026984773444706697480038757844467138996908279933 + (103694249110191027385391947080010883792655217751635671557982066674375 : Int) * 5) * (1947375234607884460142795134923867223533487400193789222335694984541399665 : Int) = (389993518167127847165485986720173499125660756127516022824928907241651808 : Int) * 5 * 389475046921576892028559026984773444706697480038757844467138996908279933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH3)) = N3.frac (389993518167127847165485986720173499125660756127516022824928907241651808) (1947375234607884460142795134923867223533487400193789222335694984541399665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1947375234607884460142795134923867223533487400193789222335694984541399665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1947375234607884460142795134923867223533487400193789222335694984541399665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389993518167127847165485986720173499125660756127516022824928907241651808 : Int) * 1947375234607884460142795134923867223533487400193789222335694984541399665 = (389993518167127847165485986720173499125660756127516022824928907241651808 : Int) * 1947375234607884460142795134923867223533487400193789222335694984541399665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH3)) = q11EdgeS000G003082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 2 3 q11EdgeS000G003082F03LogH3 q11EdgeS000G003082F03LogH2 q11EdgeS000G003082F03LogH3_exact hBridge32
theorem q11EdgeS000G003082F03LogH1_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 1 5 = q11EdgeS000G003082F03LogH1 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH1 = N3.frac (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871) (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH2 = N3.frac (389993518167127847165485986720173499125660756127516022824928907241651808) (1947375234607884460142795134923867223533487400193789222335694984541399665) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1947375234607884460142795134923867223533487400193789222335694984541399665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (389993518167127847165485986720173499125660756127516022824928907241651808 : Int) * (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) = (11978804499383725060536847890109335217999566646773590161862658597246765972557513787320876000 : Int) * 82524354228694327731961 * 1947375234607884460142795134923867223533487400193789222335694984541399665 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH2) = N3.frac (11978804499383725060536847890109335217999566646773590161862658597246765972557513787320876000) (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 + (11978804499383725060536847890109335217999566646773590161862658597246765972557513787320876000 : Int) * 3) * (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) = (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871 : Int) * 3 * 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH2)) = N3.frac (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871) (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871 : Int) * 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 = (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871 : Int) * 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH2)) = q11EdgeS000G003082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 1 4 q11EdgeS000G003082F03LogH2 q11EdgeS000G003082F03LogH1 q11EdgeS000G003082F03LogH2_exact hBridge32
theorem q11EdgeS000G003082F03LogH0_exact : hsum (q11EdgeS000G003082F03LogY ^ 2) 0 6 = q11EdgeS000G003082F03LogH0 := by
  have hBridge1 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt2 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge6 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge8 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F03LogH0 = N3.frac (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468) (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F03LogH1 = N3.frac (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871) (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613) := rfl
  have hInt19 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (153576969120937125625 : Int) * (10725704382963902291756729239148213096200874616346118266195787088962598709103880620794513888871 : Int) * (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) = (1647221170822747208759270723200467675014613853936990081949808324932236358131109542888818656693240125488199416419375 : Int) * 82524354228694327731961 * 32141176735393555700088577173774311282948625149098034028101773291096055829393969321021579038613 := rfl
  have hBridge23 : ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH1) = N3.frac (1647221170822747208759270723200467675014613853936990081949808324932236358131109542888818656693240125488199416419375) (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 + (1647221170822747208759270723200467675014613853936990081949808324932236358131109542888818656693240125488199416419375 : Int) * 1) * (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) = (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468 : Int) * 1 * 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH1)) = N3.frac (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468) (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468 : Int) * 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 = (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468 : Int) * 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F03LogY ^ 2) * q11EdgeS000G003082F03LogH1)) = q11EdgeS000G003082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 0 5 q11EdgeS000G003082F03LogH1 q11EdgeS000G003082F03LogH0 q11EdgeS000G003082F03LogH1_exact hBridge32
theorem q11EdgeS000G003082F03LogP0_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F03LogP0 := by
  have hBridge1 : q11EdgeS000G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082F03LogP1_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F03LogP1 := by
  have hBridge1 : q11EdgeS000G003082F03LogP1 = N3.frac (153576969120937125625) (82524354228694327731961) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (153576969120937125625 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 1 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP0 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153576969120937125625 : Int) * 82524354228694327731961 = (153576969120937125625 : Int) * 82524354228694327731961 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP0 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 0 q11EdgeS000G003082F03LogP0 q11EdgeS000G003082F03LogP1 q11EdgeS000G003082F03LogP0_exact hBridge19
theorem q11EdgeS000G003082F03LogP2_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F03LogP2 := by
  have hBridge1 : q11EdgeS000G003082F03LogP2 = N3.frac (23585885444373275400745249604437031640625) (6810269040863019371389828893161586106260905521) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP1 = N3.frac (153576969120937125625) (82524354228694327731961) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6810269040863019371389828893161586106260905521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153576969120937125625 : Int) * (153576969120937125625 : Int) * (6810269040863019371389828893161586106260905521 : Int) = (23585885444373275400745249604437031640625 : Int) * 82524354228694327731961 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP1 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (23585885444373275400745249604437031640625) (6810269040863019371389828893161586106260905521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6810269040863019371389828893161586106260905521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6810269040863019371389828893161586106260905521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23585885444373275400745249604437031640625 : Int) * 6810269040863019371389828893161586106260905521 = (23585885444373275400745249604437031640625 : Int) * 6810269040863019371389828893161586106260905521 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP1 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 1 q11EdgeS000G003082F03LogP1 q11EdgeS000G003082F03LogP2 q11EdgeS000G003082F03LogP1_exact hBridge19
theorem q11EdgeS000G003082F03LogP3_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F03LogP3 := by
  have hBridge1 : q11EdgeS000G003082F03LogP3 = N3.frac (3622248800580474931611745531930538740758067618549365478515625) (562013054720890176087386763325791406503170966866894436460518033056681) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP2 = N3.frac (23585885444373275400745249604437031640625) (6810269040863019371389828893161586106260905521) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (6810269040863019371389828893161586106260905521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (562013054720890176087386763325791406503170966866894436460518033056681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23585885444373275400745249604437031640625 : Int) * (153576969120937125625 : Int) * (562013054720890176087386763325791406503170966866894436460518033056681 : Int) = (3622248800580474931611745531930538740758067618549365478515625 : Int) * 6810269040863019371389828893161586106260905521 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP2 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (3622248800580474931611745531930538740758067618549365478515625) (562013054720890176087386763325791406503170966866894436460518033056681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (562013054720890176087386763325791406503170966866894436460518033056681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (562013054720890176087386763325791406503170966866894436460518033056681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3622248800580474931611745531930538740758067618549365478515625 : Int) * 562013054720890176087386763325791406503170966866894436460518033056681 = (3622248800580474931611745531930538740758067618549365478515625 : Int) * 562013054720890176087386763325791406503170966866894436460518033056681 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP2 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 2 q11EdgeS000G003082F03LogP2 q11EdgeS000G003082F03LogP3 q11EdgeS000G003082F03LogP2_exact hBridge19
theorem q11EdgeS000G003082F03LogP4_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F03LogP4 := by
  have hBridge1 : q11EdgeS000G003082F03LogP4 = N3.frac (556293992195099138818220633319677811463316799618847458380413499779907379150390625) (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP3 = N3.frac (3622248800580474931611745531930538740758067618549365478515625) (562013054720890176087386763325791406503170966866894436460518033056681) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (562013054720890176087386763325791406503170966866894436460518033056681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3622248800580474931611745531930538740758067618549365478515625 : Int) * (153576969120937125625 : Int) * (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 : Int) = (556293992195099138818220633319677811463316799618847458380413499779907379150390625 : Int) * 562013054720890176087386763325791406503170966866894436460518033056681 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP3 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (556293992195099138818220633319677811463316799618847458380413499779907379150390625) (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556293992195099138818220633319677811463316799618847458380413499779907379150390625 : Int) * 46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 = (556293992195099138818220633319677811463316799618847458380413499779907379150390625 : Int) * 46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP3 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 3 q11EdgeS000G003082F03LogP3 q11EdgeS000G003082F03LogP4 q11EdgeS000G003082F03LogP3_exact hBridge19
theorem q11EdgeS000G003082F03LogP5_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F03LogP5 := by
  have hBridge1 : q11EdgeS000G003082F03LogP5 = N3.frac (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625) (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP4 = N3.frac (556293992195099138818220633319677811463316799618847458380413499779907379150390625) (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556293992195099138818220633319677811463316799618847458380413499779907379150390625 : Int) * (153576969120937125625 : Int) * (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 : Int) = (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625 : Int) * 46379764408937309812537629399385730567025433115581578684129542988594597156412654142888281441 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP4 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625) (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625 : Int) * 3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 = (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625 : Int) * 3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP4 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 4 q11EdgeS000G003082F03LogP4 q11EdgeS000G003082F03LogP5 q11EdgeS000G003082F03LogP4_exact hBridge19
theorem q11EdgeS000G003082F03LogP6_exact : (q11EdgeS000G003082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F03LogP6 := by
  have hBridge1 : q11EdgeS000G003082F03LogP6 = N3.frac (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625) (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761) := rfl
  have hBridge2 : q11EdgeS000G003082F03LogP5 = N3.frac (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625) (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801) := rfl
  have hBridge3 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hInt4 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge8 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge10 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge9.trans hBridge8
  have hInt11 : (3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85433945261509578812744040899084989111838585041707156806095061454744368852979355916690921783447265625 : Int) * (153576969120937125625 : Int) * (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 : Int) = (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625 : Int) * 3827460107126532360646178556174666957224617187666565665029905986927757828031545728563874722785274213418734578835801 * 82524354228694327731961 := rfl
  have hBridge15 : (q11EdgeS000G003082F03LogP5 * (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625) (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625 : Int) * 315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 = (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625 : Int) * 315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 := rfl
  have hBridge19 : (q11EdgeS000G003082F03LogP5 * (q11EdgeS000G003082F03LogY ^ 2)) = q11EdgeS000G003082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03LogY ^ 2) 5 q11EdgeS000G003082F03LogP5 q11EdgeS000G003082F03LogP6 q11EdgeS000G003082F03LogP5_exact hBridge19
def q11EdgeS000G003082F03LogPositive : QI := ⟨((3905539917165 : Rat) / 1099511627776), ((3905539917167 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082F03LogPositive_exact : logPos q11EdgeS000G003082F03LogArgument q11EdgeS000G003082F03LogK = q11EdgeS000G003082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082F03LogArgument q11EdgeS000G003082F03LogK q11EdgeS000G003082F03LogDown q11EdgeS000G003082F03LogUp q11EdgeS000G003082F03LogY q11EdgeS000G003082F03LogH0 q11EdgeS000G003082F03LogP6 q11EdgeS000G003082F03LogPositive
    q11EdgeS000G003082F03LogDown_exact q11EdgeS000G003082F03LogUp_exact q11EdgeS000G003082F03LogY_exact q11EdgeS000G003082F03LogH0_exact q11EdgeS000G003082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03LogDown = N3.frac (149831570997) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G003082F03LogUp = N3.frac (1198652567977) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F03LogY = N3.frac (12392617525) (287270524469) := rfl
  have hBridge7 : q11EdgeS000G003082F03LogH0 = N3.frac (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468) (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093) := rfl
  have hBridge8 : q11EdgeS000G003082F03LogP6 = N3.frac (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625) (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (149831570997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 149831570996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (287270524469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 287270524468 rfl
  have hInt15 : (0 : Int) * 287270524469 ≤ (12392617525 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12392617525 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G003082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12392617525 : Int) * (2654077075409509673136561010152244669031674324906866995947674657265868411183992299437654001546888270024671262549629468 : Int) * (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) = (32890962077420636126969167692644410203529752018933383926825256940631369456782648969476118624456344684324673270636414327393226700 : Int) * 287270524469 * 2652429854238686925927801739429044201356659711052930005865724848940936174825861189894765182890195029899183063133210093 := rfl
  have hBridge21 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0) = N3.frac (32890962077420636126969167692644410203529752018933383926825256940631369456782648969476118624456344684324673270636414327393226700) (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (32890962077420636126969167692644410203529752018933383926825256940631369456782648969476118624456344684324673270636414327393226700 : Int) * (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) = (65781924154841272253938335385288820407059504037866767853650513881262738913565297938952237248912689368649346541272828654786453400 : Int) * 1 * 761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) = N3.frac (65781924154841272253938335385288820407059504037866767853650513881262738913565297938952237248912689368649346541272828654786453400) (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (90736886845190142040276275302842884645648337877495432381638565747176960393418976301288446289409387381811157986325988074392309673077103113254455835909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12392617525 : Int) * (13120686373306689249258405784111171926376951183724303861798984551208663051103091089491709799346342468047201633453369140625 : Int) * (90736886845190142040276275302842884645648337877495432381638565747176960393418976301288446289409387381811157986325988074392309673077103113254455835909 : Int) = (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 287270524469 * 315858673676706295442622657451109945067241822697267115148299338718874514721415793069477741962222084440271360328770521824226334260158735761 := rfl
  have hBridge31 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) = N3.frac (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125) (90736886845190142040276275302842884645648337877495432381638565747176960393418976301288446289409387381811157986325988074392309673077103113254455835909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (287270524469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (12392617525 : Int) * (12392617525 : Int) * (82524354228694327731961 : Int) = (153576969120937125625 : Int) * 287270524469 * 287270524469 := rfl
  have hBridge36 : (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) = N3.frac (153576969120937125625) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G003082F03LogY ^ 2) = (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogY) := pow_two q11EdgeS000G003082F03LogY
  have hBridge38 : (q11EdgeS000G003082F03LogY ^ 2) = N3.frac (153576969120937125625) (82524354228694327731961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 82524354228694327731961 - (153576969120937125625 : Int) * 1) * (82524354228694327731961 : Int) = (82370777259573390606336 : Int) * 1 * 82524354228694327731961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2)) = N3.frac (82370777259573390606336) (82524354228694327731961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (90736886845190142040276275302842884645648337877495432381638565747176960393418976301288446289409387381811157986325988074392309673077103113254455835909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (82524354228694327731961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (90568026437866792193840825722739032085807868914250927638263048241068667158540411650932012398368560932913540078427024250499019598946990635425447542784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (82370777259573390606336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 82524354228694327731961 * (90568026437866792193840825722739032085807868914250927638263048241068667158540411650932012398368560932913540078427024250499019598946990635425447542784 : Int) = (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 90736886845190142040276275302842884645648337877495432381638565747176960393418976301288446289409387381811157986325988074392309673077103113254455835909 * (82370777259573390606336 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))) = N3.frac (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125) (90568026437866792193840825722739032085807868914250927638263048241068667158540411650932012398368560932913540078427024250499019598946990635425447542784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (90568026437866792193840825722739032085807868914250927638263048241068667158540411650932012398368560932913540078427024250499019598946990635425447542784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * (45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 : Int) = (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 1 * 90568026437866792193840825722739032085807868914250927638263048241068667158540411650932012398368560932913540078427024250499019598946990635425447542784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2)))) = N3.frac (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125) (45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G003082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G003082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G003082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G003082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198652567977 : Int) * 137438953472 - (149831570997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198652567976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149831570997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1198652567976 : Int) = (1 : Int) * 1099511627776 * (149831570997 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) / q11EdgeS000G003082F03LogDown) = N3.frac (1) (1198652567976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((65781924154841272253938335385288820407059504037866767853650513881262738913565297938952237248912689368649346541272828654786453400 : Int) * 45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 - (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617) * (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) = (301028234570254487519072929757317663997787938598315516004449392862056898491098016956095854838185789286990557651778246137249018435153599807349148706175 : Int) * 761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 * 45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) = N3.frac (301028234570254487519072929757317663997787938598315516004449392862056898491098016956095854838185789286990557651778246137249018435153599807349148706175) (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G003082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((301028234570254487519072929757317663997787938598315516004449392862056898491098016956095854838185789286990557651778246137249018435153599807349148706175 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184) * (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Int) = (1181182420551328715925146311479981361596928976807199340820886356098350552075835100881462456126471337474761498160728526382004354986892248428632876203763037049124591439 : Int) * 3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogK : Rat) * L2.lo)) = N3.frac (1181182420551328715925146311479981361596928976807199340820886356098350552075835100881462456126471337474761498160728526382004354986892248428632876203763037049124591439) (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((65781924154841272253938335385288820407059504037866767853650513881262738913565297938952237248912689368649346541272828654786453400 : Int) * 45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 + (162599647889869169390088812773737475763107014995491302806155273976512737658920137217306306201593717214173503489942848682403564453125 : Int) * 761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617) * (1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728 : Int) = (100342744856751504186472901599056583357155035251295594507643234055905843546336736446352484770628973584053904232403565706656185295450765632499358162475 : Int) * 761964915344380815921172960114032004335110876520137199004194023746108534146079818765661597006467031476835454740919201827674265617 * 45284013218933396096920412861369516042903934457125463819131524120534333579270205825466006199184280466456770039213512125249509799473495317712723771392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) = N3.frac (100342744856751504186472901599056583357155035251295594507643234055905843546336736446352484770628973584053904232403565706656185295450765632499358162475) (1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198652567976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((100342744856751504186472901599056583357155035251295594507643234055905843546336736446352484770628973584053904232403565706656185295450765632499358162475 : Int) * 1198652567976 + (1 : Int) * 1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728) * (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) = (301028234573163503130177392958726402496042243433279344802207820883411803615746372504767598408068363993891408164495328995244587997310771918445480942209 : Int) * 1162289672619290499820957263441817578434534317732886904691042452427047895201268616186960825779063198639057097673146811214737418186486379821293243465728 * 1198652567976 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) / q11EdgeS000G003082F03LogDown)) = N3.frac (301028234573163503130177392958726402496042243433279344802207820883411803615746372504767598408068363993891408164495328995244587997310771918445480942209) (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G003082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((301028234573163503130177392958726402496042243433279344802207820883411803615746372504767598408068363993891408164495328995244587997310771918445480942209 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184) * (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Int) = (1181182420551606141274242496047499414269846215403790440795926452647131776202175394034755823702870339926630057320904138911528340470753635135873685979004058748774344881 : Int) * 3486869017857871499462871790325452735303602953198660714073127357281143685603805848560882477337189595917171293019440433644212254559459139463879730397184 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) / q11EdgeS000G003082F03LogDown)) + ((q11EdgeS000G003082F03LogK : Rat) * L2.hi)) = N3.frac (1181182420551606141274242496047499414269846215403790440795926452647131776202175394034755823702870339926630057320904138911528340470753635135873685979004058748774344881) (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905539917165 : Int) * 332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 ≤ (1181182420551328715925146311479981361596928976807199340820886356098350552075835100881462456126471337474761498160728526382004354986892248428632876203763037049124591439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201946452330262655851618157009464880982960516202726766117864902010200500180555135304479742956632427185749489941565420637589336405592362356997186464375208925844209664 rfl
  have hInt114 : (1181182420551328715925146311479981361596928976807199340820886356098350552075835100881462456126471337474761498160728526382004354986892248428632876203763037049124591439 : Int) * 1099511627776 < ((3905539917165 : Int)+1) * 332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130587290370111136745472734859646440972110261041713380716806820142618531115584185885484787734246402380936309945084706167164182133784768100297251935624791074155790335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogK : Rat) * L2.lo))) = N3.frac (3905539917165) 1099511627776 := root129_rdn_cert (3905539917165 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905539917167 : Int)-1) * 332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 < (1181182420551606141274242496047499414269846215403790440795926452647131776202175394034755823702870339926630057320904138911528340470753635135873685979004058748774344881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174445106800959807477231935805294278896743877188976146501836707915680671559034293305682438582368172619506936409693431628264094297166753491331219775613785016323014655 rfl
  have hInt118 : (1181182420551606141274242496047499414269846215403790440795926452647131776202175394034755823702870339926630057320904138911528340470753635135873685979004058748774344881 : Int) * 1099511627776 ≤ (3905539917167 : Int) * 332533742700373792597090891869111321955070777244440146834671722152819031296139321189964530690878829566685799886650126804753518539377130457294438400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158088635899413985119858956063817043058326900055464000332835014237138359737105027884282092108510656947178863476956695176489424242210376965963218624386214983676985344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) / q11EdgeS000G003082F03LogDown)) + ((q11EdgeS000G003082F03LogK : Rat) * L2.hi))) = N3.frac (3905539917167) 1099511627776 := root129_rup_cert (3905539917167 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G003082F03LogPositive.lo = N3.frac (3905539917165) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G003082F03LogPositive.hi = N3.frac (3905539917167) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905539917165 : Int) * 1099511627776 = (3905539917165 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogK : Rat) * L2.lo))) = q11EdgeS000G003082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905539917167 : Int) * 1099511627776 = (3905539917167 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G003082F03LogY * q11EdgeS000G003082F03LogP6) / ((1 : Rat) - (q11EdgeS000G003082F03LogY ^ 2))))) + ((q11EdgeS000G003082F03LogUp - q11EdgeS000G003082F03LogDown) / q11EdgeS000G003082F03LogDown)) + ((q11EdgeS000G003082F03LogK : Rat) * L2.hi))) = q11EdgeS000G003082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G003082F03LogValue : QI := ⟨((3905539917165 : Rat) / 1099511627776), ((3905539917167 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G003082F03LogValue_exact : logI q11EdgeS000G003082F03LogArgument = q11EdgeS000G003082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082F03LogArgument q11EdgeS000G003082F03LogK q11EdgeS000G003082F03LogPositive q11EdgeS000G003082F03LogValue q11EdgeS000G003082F03LogK_exact q11EdgeS000G003082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03LogArgument = N3.frac (872147097810766994248887491766149650244266441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (872147097810766994248887491766149650244266441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872147097810766994248887491766149650244266440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F03LogPositive.lo = N3.frac (3905539917165) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082F03LogPositive.hi = N3.frac (3905539917167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G003082F03LogValue.lo = N3.frac (3905539917165) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082F03LogValue.hi = N3.frac (3905539917167) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3905539917165 : Int) * 1099511627776 = (3905539917165 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082F03LogPositive.lo = q11EdgeS000G003082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3905539917167 : Int) * 1099511627776 = (3905539917167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G003082F03LogPositive.hi = q11EdgeS000G003082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082F03AtanMagnitude : Rat := ((29532120699914674173021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082F03AtanReduced : Rat := ((30737215850000000000 : Rat) / 29532120699914674173021)
def q11EdgeS000G003082F03AtanRatio : Rat := ((30737215850000000000 : Rat) / 29532120699914674173021)
def q11EdgeS000G003082F03AtanDown : Rat := ((1144378575 : Rat) / 1099511627776)
def q11EdgeS000G003082F03AtanUp : Rat := ((71523661 : Rat) / 68719476736)
def q11EdgeS000G003082F03AtanIndex : Nat := 0
theorem q11EdgeS000G003082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082F03AtanArgument = q11EdgeS000G003082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082F03AtanArgument = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (29532120699914674173021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532120699914674173021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082F03AtanMagnitude = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29532120699914674173021 : Int) * 30737215850000000000 = (29532120699914674173021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082F03AtanArgument = q11EdgeS000G003082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082F03AtanMagnitude = q11EdgeS000G003082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G003082F03AtanMagnitude = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (29532120699914674173021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29501383484064674173020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (29532120699914674173021 : Int) = (30737215850000000000 : Int) * 1 * (29532120699914674173021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082F03AtanMagnitude) = N3.frac (30737215850000000000) (29532120699914674173021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082F03AtanReduced = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hInt14 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 29532120699914674173021 = (30737215850000000000 : Int) * 29532120699914674173021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082F03AtanMagnitude) = q11EdgeS000G003082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082F03AtanIndex_exact : atIdx q11EdgeS000G003082F03AtanReduced = q11EdgeS000G003082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G003082F03AtanReduced = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29532120699914674173021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29532120699914674173020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 29532120699914674173021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29286222973114674173020 rfl
  have hBridge13 : q11EdgeS000G003082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082F03AtanIndex]
theorem q11EdgeS000G003082F03AtanRatio_exact : (q11EdgeS000G003082F03AtanReduced - (q11EdgeS000G003082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082F03AtanReduced * ((q11EdgeS000G003082F03AtanIndex : Rat) / 4)) = q11EdgeS000G003082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G003082F03AtanReduced = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 29532120699914674173021) * (29532120699914674173021 : Int) = (30737215850000000000 : Int) * 29532120699914674173021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082F03AtanReduced - ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (29532120699914674173021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29532120699914674173021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082F03AtanReduced * ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082F03AtanReduced * ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (29532120699914674173021 : Int) = (30737215850000000000 : Int) * 29532120699914674173021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F03AtanReduced - ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F03AtanReduced * ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (29532120699914674173021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082F03AtanRatio = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hInt35 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29532120699914674173021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 29532120699914674173021 = (30737215850000000000 : Int) * 29532120699914674173021 := rfl
  have hBridge38 : ((q11EdgeS000G003082F03AtanReduced - ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F03AtanReduced * ((q11EdgeS000G003082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082F03AtanDown_exact : rdn q11EdgeS000G003082F03AtanRatio = q11EdgeS000G003082F03AtanDown := by
  have hBridge1 : q11EdgeS000G003082F03AtanRatio = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hInt2 : 0 < (29532120699914674173021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1144378575 : Int) * 29532120699914674173021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29239409997888924574925 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((1144378575 : Int)+1) * 29532120699914674173021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292710702025749598095 rfl
  have hBridge5 : (rdn q11EdgeS000G003082F03AtanRatio) = N3.frac (1144378575) 1099511627776 := root129_rdn_cert (1144378575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1144378575 : Int) * 1099511627776 = (1144378575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082F03AtanRatio) = q11EdgeS000G003082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082F03AtanUp_exact : rup q11EdgeS000G003082F03AtanRatio = q11EdgeS000G003082F03AtanUp := by
  have hBridge1 : q11EdgeS000G003082F03AtanRatio = N3.frac (30737215850000000000) (29532120699914674173021) := rfl
  have hInt2 : 0 < (29532120699914674173021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1144378576 : Int)-1) * 29532120699914674173021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29239409997888924574924 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (1144378576 : Int) * 29532120699914674173021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292710702025749598096 rfl
  have hBridge5 : (rup q11EdgeS000G003082F03AtanRatio) = N3.frac (1144378576) 1099511627776 := root129_rup_cert (1144378576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F03AtanUp = N3.frac (71523661) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1144378576 : Int) * 68719476736 = (71523661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082F03AtanRatio) = q11EdgeS000G003082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082F03AtanH0 : Rat := ((198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G003082F03AtanH1 : Rat := ((164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G003082F03AtanH2 : Rat := ((136047118718797631892474440306120452738830085980502402568303083573647850877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G003082F03AtanH3 : Rat := ((16076504465393188228330450536854500607245263287111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G003082F03AtanH4 : Rat := ((13298172229340014650492311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F03AtanP1 : Rat := ((1309602322919030625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082F03AtanP2 : Rat := ((1715058244194920965822839789687890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082F03AtanP3 : Rat := ((2246044260539102567521934466255021308973761926025390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082F03AtanP4 : Rat := ((2941424780980965154763801432508194684122911698372518324933349761962890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082F03AtanP5 : Rat := ((3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082F03AtanP6 : Rat := ((5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082F03AtanH6_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 6 0 = q11EdgeS000G003082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082F03AtanH5_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 5 1 = q11EdgeS000G003082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1309602322919030625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH6)) = q11EdgeS000G003082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 5 0 q11EdgeS000G003082F03AtanH6 q11EdgeS000G003082F03AtanH5 q11EdgeS000G003082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3bba10e4b88e10bd : q11EdgeS000G003082F03AtanH4 = N3.frac (13298172229340014650492311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanH4_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 4 2 = q11EdgeS000G003082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH4 = N3.frac (13298172229340014650492311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bba10e4b88e10bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1309602322919030625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1309602322919030625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH5) = N3.frac (-1309602322919030625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1309602322919030625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298172229340014650492311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH5)) = N3.frac (13298172229340014650492311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298172229340014650492311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298172229340014650492311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH5)) = q11EdgeS000G003082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 4 1 q11EdgeS000G003082F03AtanH5 q11EdgeS000G003082F03AtanH4 q11EdgeS000G003082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_44a32906a2caa4a7 : q11EdgeS000G003082F03AtanH3 = N3.frac (16076504465393188228330450536854500607245263287111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanH3_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 3 3 = q11EdgeS000G003082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH3 = N3.frac (16076504465393188228330450536854500607245263287111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44a32906a2caa4a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH4 = N3.frac (13298172229340014650492311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3bba10e4b88e10bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1309602322919030625 : Int) * (13298172229340014650492311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1935035249124558583231860658944138570669375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH4) = N3.frac (-1935035249124558583231860658944138570669375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1935035249124558583231860658944138570669375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076504465393188228330450536854500607245263287111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH4)) = N3.frac (16076504465393188228330450536854500607245263287111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076504465393188228330450536854500607245263287111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076504465393188228330450536854500607245263287111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH4)) = q11EdgeS000G003082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 3 2 q11EdgeS000G003082F03AtanH4 q11EdgeS000G003082F03AtanH3 q11EdgeS000G003082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a4614c7347d717a6 : q11EdgeS000G003082F03AtanH2 = N3.frac (136047118718797631892474440306120452738830085980502402568303083573647850877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanH2_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 2 4 = q11EdgeS000G003082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH2 = N3.frac (136047118718797631892474440306120452738830085980502402568303083573647850877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4614c7347d717a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH3 = N3.frac (16076504465393188228330450536854500607245263287111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_44a32906a2caa4a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1309602322919030625 : Int) * (16076504465393188228330450536854500607245263287111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21053827592297087893450216854595977234815784051441412118785176774375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH3) = N3.frac (-21053827592297087893450216854595977234815784051441412118785176774375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21053827592297087893450216854595977234815784051441412118785176774375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047118718797631892474440306120452738830085980502402568303083573647850877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH3)) = N3.frac (136047118718797631892474440306120452738830085980502402568303083573647850877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047118718797631892474440306120452738830085980502402568303083573647850877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047118718797631892474440306120452738830085980502402568303083573647850877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH3)) = q11EdgeS000G003082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 2 3 q11EdgeS000G003082F03AtanH3 q11EdgeS000G003082F03AtanH2 q11EdgeS000G003082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aaf87763d286c4e9 : q11EdgeS000G003082F03AtanH1 = N3.frac (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanH1_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 1 5 = q11EdgeS000G003082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH1 = N3.frac (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aaf87763d286c4e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH2 = N3.frac (136047118718797631892474440306120452738830085980502402568303083573647850877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a4614c7347d717a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1309602322919030625 : Int) * (136047118718797631892474440306120452738830085980502402568303083573647850877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-35633524540115702464014313647441290677904442233875113763498668538831694320989150863079221625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH2) = N3.frac (-35633524540115702464014313647441290677904442233875113763498668538831694320989150863079221625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-35633524540115702464014313647441290677904442233875113763498668538831694320989150863079221625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH2)) = N3.frac (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH2)) = q11EdgeS000G003082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 1 4 q11EdgeS000G003082F03AtanH2 q11EdgeS000G003082F03AtanH1 q11EdgeS000G003082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad12ee34b74bc8c7 : q11EdgeS000G003082F03AtanH0 = N3.frac (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanH0_exact : hsum (-q11EdgeS000G003082F03AtanDown ^ 2) 0 6 = q11EdgeS000G003082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge8 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (-1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F03AtanH0 = N3.frac (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad12ee34b74bc8c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F03AtanH1 = N3.frac (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aaf87763d286c4e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1309602322919030625 : Int) * (164470894865336455997309279332114570500536214508135561660580913306305302390026359384315491456451477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-71797155322738763129242170651991998666809255021219593165338944250822611956618416129075325607794032489978118396494375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH1) = N3.frac (-71797155322738763129242170651991998666809255021219593165338944250822611956618416129075325607794032489978118396494375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-71797155322738763129242170651991998666809255021219593165338944250822611956618416129075325607794032489978118396494375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH1)) = N3.frac (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F03AtanDown ^ 2)) * q11EdgeS000G003082F03AtanH1)) = q11EdgeS000G003082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F03AtanDown ^ 2) 0 5 q11EdgeS000G003082F03AtanH1 q11EdgeS000G003082F03AtanH0 q11EdgeS000G003082F03AtanH1_exact hBridge33
theorem q11EdgeS000G003082F03AtanP0_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf849e526f44df66 : q11EdgeS000G003082F03AtanP1 = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP1_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP1 = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf849e526f44df66
  have hBridge2 : q11EdgeS000G003082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP0 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1309602322919030625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1309602322919030625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP0 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 0 q11EdgeS000G003082F03AtanP0 q11EdgeS000G003082F03AtanP1 q11EdgeS000G003082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4ecbbd87b20cc29e : q11EdgeS000G003082F03AtanP2 = N3.frac (1715058244194920965822839789687890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP2_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP2 = N3.frac (1715058244194920965822839789687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ecbbd87b20cc29e
  have hBridge2 : q11EdgeS000G003082F03AtanP1 = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bf849e526f44df66
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1309602322919030625 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1715058244194920965822839789687890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP1 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (1715058244194920965822839789687890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1715058244194920965822839789687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1715058244194920965822839789687890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP1 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 1 q11EdgeS000G003082F03AtanP1 q11EdgeS000G003082F03AtanP2 q11EdgeS000G003082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb71d03817f34aa6 : q11EdgeS000G003082F03AtanP3 = N3.frac (2246044260539102567521934466255021308973761926025390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP3_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP3 = N3.frac (2246044260539102567521934466255021308973761926025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb71d03817f34aa6
  have hBridge2 : q11EdgeS000G003082F03AtanP2 = N3.frac (1715058244194920965822839789687890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ecbbd87b20cc29e
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1715058244194920965822839789687890625 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2246044260539102567521934466255021308973761926025390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP2 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (2246044260539102567521934466255021308973761926025390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2246044260539102567521934466255021308973761926025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2246044260539102567521934466255021308973761926025390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP2 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 2 q11EdgeS000G003082F03AtanP2 q11EdgeS000G003082F03AtanP3 q11EdgeS000G003082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1486f7ff08261283 : q11EdgeS000G003082F03AtanP4 = N3.frac (2941424780980965154763801432508194684122911698372518324933349761962890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP4_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP4 = N3.frac (2941424780980965154763801432508194684122911698372518324933349761962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1486f7ff08261283
  have hBridge2 : q11EdgeS000G003082F03AtanP3 = N3.frac (2246044260539102567521934466255021308973761926025390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb71d03817f34aa6
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2246044260539102567521934466255021308973761926025390625 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2941424780980965154763801432508194684122911698372518324933349761962890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP3 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (2941424780980965154763801432508194684122911698372518324933349761962890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2941424780980965154763801432508194684122911698372518324933349761962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2941424780980965154763801432508194684122911698372518324933349761962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP3 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 3 q11EdgeS000G003082F03AtanP3 q11EdgeS000G003082F03AtanP4 q11EdgeS000G003082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f25ae2270f555bc9 : q11EdgeS000G003082F03AtanP5 = N3.frac (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP5_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP5 = N3.frac (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f25ae2270f555bc9
  have hBridge2 : q11EdgeS000G003082F03AtanP4 = N3.frac (2941424780980965154763801432508194684122911698372518324933349761962890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1486f7ff08261283
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2941424780980965154763801432508194684122911698372518324933349761962890625 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP4 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP4 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 4 q11EdgeS000G003082F03AtanP4 q11EdgeS000G003082F03AtanP5 q11EdgeS000G003082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b2dd691370dbdf6 : q11EdgeS000G003082F03AtanP6 = N3.frac (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanP6_exact : (q11EdgeS000G003082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G003082F03AtanP6 = N3.frac (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b2dd691370dbdf6
  have hBridge2 : q11EdgeS000G003082F03AtanP5 = N3.frac (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f25ae2270f555bc9
  have hBridge3 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1144378575 : Int) * (1144378575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1309602322919030625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F03AtanDown ^ 2) = (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanDown) := pow_two q11EdgeS000G003082F03AtanDown
  have hBridge10 : (q11EdgeS000G003082F03AtanDown ^ 2) = N3.frac (1309602322919030625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3852096725864272859335188236845456200249323171760770734295372342492198355412387847900390625 : Int) * (1309602322919030625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F03AtanP5 * (q11EdgeS000G003082F03AtanDown ^ 2)) = N3.frac (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F03AtanP5 * (q11EdgeS000G003082F03AtanDown ^ 2)) = q11EdgeS000G003082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F03AtanDown ^ 2) 5 q11EdgeS000G003082F03AtanP5 q11EdgeS000G003082F03AtanP6 q11EdgeS000G003082F03AtanP5_exact hBridge19
def q11EdgeS000G003082F03AtanSeries : QI := ⟨((3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Rat) / (1001 * 2 ^ 520)), ((3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G003082F03AtanShifted : QI := ⟨((3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Rat) / (1001 * 2 ^ 520)), ((3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G003082F03AtanPositive : QI := ⟨((514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G003082F03AtanValue : QI := ⟨((107872778001 : Rat) / 68719476736), ((862982224009 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aefd92995cddb122 : q11EdgeS000G003082F03AtanSeries.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccc4c79b71b011a8 : q11EdgeS000G003082F03AtanSeries.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanSeries_exact : atser q11EdgeS000G003082F03AtanRatio = q11EdgeS000G003082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082F03AtanRatio q11EdgeS000G003082F03AtanDown q11EdgeS000G003082F03AtanUp q11EdgeS000G003082F03AtanH0 q11EdgeS000G003082F03AtanP6 q11EdgeS000G003082F03AtanSeries
    q11EdgeS000G003082F03AtanDown_exact q11EdgeS000G003082F03AtanUp_exact q11EdgeS000G003082F03AtanH0_exact q11EdgeS000G003082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03AtanDown = N3.frac (1144378575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082F03AtanUp = N3.frac (71523661) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G003082F03AtanH0 = N3.frac (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ad12ee34b74bc8c7
  have hBridge7 : q11EdgeS000G003082F03AtanP6 = N3.frac (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b2dd691370dbdf6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (1144378575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1144378575 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (1144378575 : Int) * (198833168815536638664742647002061262331388679238595189268367605114685616072684815368066563127245005226532054263783160495577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (227540418391858256415448093117946889449495754518195647696789812517306636894256145435046114016704182757006304450210847316924701062775 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) = N3.frac (227540418391858256415448093117946889449495754518195647696789812517306636894256145435046114016704182757006304450210847316924701062775) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1144378575 : Int) * (5044714820300644054958438242365250524796538244791570812513148132003547211660963505373553323805332183837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) = N3.frac (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat)) = N3.frac (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((227540418391858256415448093117946889449495754518195647696789812517306636894256145435046114016704182757006304450210847316924701062775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) - ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat))) = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((227540418391858256415448093117946889449495754518195647696789812517306636894256145435046114016704182757006304450210847316924701062775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5773063557337032115195559240023450025084664601507578978435388628066131253025796799406391795382859621942043304443359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (3576033328397827506786764475451776149625694678068413570151922349610128871943052786104414083486732603117771828834105734188439992989628202770692529684369251075 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) + ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat))) = N3.frac (3576033328397827506786764475451776149625694678068413570151922349610128871943052786104414083486732603117771828834105734188439992989628202770692529684369251075) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((71523661 : Int) * 1099511627776 - (1144378575 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082F03AtanUp - q11EdgeS000G003082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((3576033328397827506786764475451776149625694678068413570151922349610128871943052786104414083486732603117771828834105734188439992989628202770692529684369251075 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) + ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F03AtanUp - q11EdgeS000G003082F03AtanDown)) = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082F03AtanSeries.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aefd92995cddb122
  have hBridge52 : q11EdgeS000G003082F03AtanSeries.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc4c79b71b011a8
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) - ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat))) = q11EdgeS000G003082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanH0) + ((q11EdgeS000G003082F03AtanDown * q11EdgeS000G003082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F03AtanUp - q11EdgeS000G003082F03AtanDown)) = q11EdgeS000G003082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ced50ace5c139d1b : q11EdgeS000G003082F03AtanShifted.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_016d01ff4f03e065 : q11EdgeS000G003082F03AtanShifted.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanShifted_exact : atanS q11EdgeS000G003082F03AtanReduced = q11EdgeS000G003082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082F03AtanReduced q11EdgeS000G003082F03AtanRatio q11EdgeS000G003082F03AtanIndex q11EdgeS000G003082F03AtanSeries q11EdgeS000G003082F03AtanShifted
    q11EdgeS000G003082F03AtanIndex_exact q11EdgeS000G003082F03AtanRatio_exact q11EdgeS000G003082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03AtanSeries.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aefd92995cddb122
  have hBridge5 : q11EdgeS000G003082F03AtanSeries.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccc4c79b71b011a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082F03AtanSeries.lo) = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082F03AtanSeries.hi) = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082F03AtanShifted.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ced50ace5c139d1b
  have hBridge17 : q11EdgeS000G003082F03AtanShifted.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_016d01ff4f03e065
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082F03AtanSeries.lo) = q11EdgeS000G003082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082F03AtanSeries.hi) = q11EdgeS000G003082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_04e9beabde9f667b : q11EdgeS000G003082F03AtanPositive.lo = N3.frac (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a321bf9b1f232bb2 : q11EdgeS000G003082F03AtanPositive.hi = N3.frac (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F03AtanPositive_exact : atanP q11EdgeS000G003082F03AtanMagnitude = q11EdgeS000G003082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082F03AtanMagnitude q11EdgeS000G003082F03AtanReduced q11EdgeS000G003082F03AtanShifted q11EdgeS000G003082F03AtanPositive
    q11EdgeS000G003082F03AtanReduced_exact q11EdgeS000G003082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03AtanMagnitude = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (29532120699914674173021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29501383484064674173020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082F03AtanShifted.lo = N3.frac (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ced50ace5c139d1b
  have hBridge24 : q11EdgeS000G003082F03AtanShifted.hi = N3.frac (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_016d01ff4f03e065
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (3576033331522697805653072699064754976648654150122760310959558471620144988528049896662999469227159012284327291965092492240968022507971626425660103275965717251 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F03AtanShifted.hi) = N3.frac (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (3576033328397827506786764475451776148736642890238510624411806226646517568080014437472246920807682754395587615868133027079855656500667820991617860800091907325 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F03AtanShifted.lo) = N3.frac (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082F03AtanPositive.lo = N3.frac (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04e9beabde9f667b
  have hBridge46 : q11EdgeS000G003082F03AtanPositive.hi = N3.frac (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a321bf9b1f232bb2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F03AtanShifted.hi) = q11EdgeS000G003082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F03AtanShifted.lo) = q11EdgeS000G003082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082F03AtanValue_exact : atanI q11EdgeS000G003082F03AtanArgument = q11EdgeS000G003082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082F03AtanArgument q11EdgeS000G003082F03AtanMagnitude q11EdgeS000G003082F03AtanPositive q11EdgeS000G003082F03AtanValue
    q11EdgeS000G003082F03AtanMagnitude_exact q11EdgeS000G003082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03AtanArgument = N3.frac (29532120699914674173021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (29532120699914674173021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532120699914674173021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F03AtanPositive.lo = N3.frac (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04e9beabde9f667b
  have hBridge10 : q11EdgeS000G003082F03AtanPositive.hi = N3.frac (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a321bf9b1f232bb2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1725964448016 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14658669609396487329436165961146949530696952212675187325797952664886569720851317683376358029882004859569398634925446734761953512998462448416787282668189688901416527748661248 rfl
  have hInt13 : (514356140184833566638478103739140757560270478961222572347098906365516992200597158973497562251702093843189115877865301558371992190225774327483363137594992276140199093141656173 : Int) * 1099511627776 < ((1725964448016 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 313007730241007313858884122691295725606188916596235598101479513281536423299256605260438978211941001271234358446243316373260693867244665396221398329028347911098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G003082F03AtanPositive.lo) = N3.frac (1725964448016) 1099511627776 := root129_rdn_cert (1725964448016 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1725964448018 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14658671410761570664531997731710404755716919627340713869154541214378030940163416461574838722997198905068077570662872274248532048768552177036704878147199167319828135344603135 rfl
  have hInt17 : (514356140185131577494729387801344148601039504574014152186115297555433817419509062380194127342346177870319762123521529575129174920448904043657673823462794391682321600789982611 : Int) * 1099511627776 ≤ (1725964448018 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 313007728439642230523788290920732270381168949181570071558122924732044962079944506482240497518825807225735679510505890833774115331474575667601480733549338432680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G003082F03AtanPositive.hi) = N3.frac (1725964448018) 1099511627776 := root129_rup_cert (1725964448018 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082F03AtanValue.lo = N3.frac (107872778001) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G003082F03AtanValue.hi = N3.frac (862982224009) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725964448016 : Int) * 68719476736 = (107872778001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082F03AtanPositive.lo) = q11EdgeS000G003082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725964448018 : Int) * 549755813888 = (862982224009 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082F03AtanPositive.hi) = q11EdgeS000G003082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082F03 : EV := ⟨⟨((1262569869191 : Rat) / 274877906944), ((5050279476771 : Rat) / 1099511627776)⟩, ⟨((3905539917165 : Rat) / 2199023255552), ((3905539917167 : Rat) / 2199023255552)⟩, ⟨((107872778001 : Rat) / 68719476736), ((862982224009 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G003082F03AtU_exact : edge q11EdgeS000G003082F03U q11EdgeS000G003082Y = q11EdgeS000G003082F03 := by
  refine q11Edge082_exact q11EdgeS000G003082F03U q11EdgeS000G003082Y q11EdgeS000G003082F03LogArgument q11EdgeS000G003082F03AtanArgument q11EdgeS000G003082F03LogValue q11EdgeS000G003082F03AtanValue q11EdgeS000G003082F03
    q11EdgeS000G003082F03LogArgument_exact q11EdgeS000G003082F03AtanArgument_exact q11EdgeS000G003082F03LogValue_exact q11EdgeS000G003082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F03U = N3.frac (29532120699914674173021) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (29532120699914674173021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29532120699914674173021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082F03LogValue.lo = N3.frac (3905539917165) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082F03LogValue.hi = N3.frac (3905539917167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3905539917165 : Int) * (2199023255552 : Int) = (3905539917165 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) = N3.frac (3905539917165) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3905539917167 : Int) * (2199023255552 : Int) = (3905539917167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) = N3.frac (3905539917167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082F03AtanValue.lo = N3.frac (107872778001) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G003082F03AtanValue.hi = N3.frac (862982224009) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3905539917165 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706516661613 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) - (1 : Rat)) = N3.frac (1706516661613) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29532120699914674173021 : Int) * (1706516661613 : Int) * (10995195512914132082086683607040000 : Int) = (50397056027170562743694428470942873 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) - (1 : Rat))) = N3.frac (50397056027170562743694428470942873) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536874780904010355570638848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (107872778001 : Int) * (536874780904010355570638848 : Int) = (5180795096493544556015625 : Int) * 1000007206395287729 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.lo) = N3.frac (5180795096493544556015625) (536874780904010355570638848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536874780904010355570638848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50397056027170562743694428470942873 : Int) * 536874780904010355570638848 + (5180795096493544556015625 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (50503158710746750536201628470942873 : Int) * 10995195512914132082086683607040000 * 536874780904010355570638848 := rfl
  have hBridge57 : ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.lo)) = N3.frac (50503158710746750536201628470942873) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3905539917167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1706516661615 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) - (1 : Rat)) = N3.frac (1706516661615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29532120699914674173021 : Int) * (1706516661615 : Int) * (2199039102582826416417336721408000 : Int) = (10079411205445925397018851563857783 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) - (1 : Rat))) = N3.frac (10079411205445925397018851563857783) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (862982224009 : Int) * (4294998247232082844565110784 : Int) = (41446360771996383347890625 : Int) * 1000007206395287729 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.hi) = N3.frac (41446360771996383347890625) (4294998247232082844565110784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4294998247232082844565110784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199039102582826416417336721408000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10079411205445925397018851563857783 : Int) * 4294998247232082844565110784 + (41446360771996383347890625 : Int) * 2199039102582826416417336721408000) * (2199039102582826416417336721408000 : Int) = (10100631742161187545292971563857783 : Int) * 2199039102582826416417336721408000 * 4294998247232082844565110784 := rfl
  have hBridge77 : ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.hi)) = N3.frac (10100631742161187545292971563857783) (2199039102582826416417336721408000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5050279476764 : Int) * 10995195512914132082086683607040000 ≤ (50503158710746750536201628470942873 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4969650179730951974396822917480448 rfl
  have hInt80 : (50503158710746750536201628470942873 : Int) * 1099511627776 < ((5050279476764 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6025545333183180107689860689559551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.lo))) = N3.frac (5050279476764) 1099511627776 := root129_rdn_cert (5050279476764 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199039102582826416417336721408000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5050279476771 : Int)-1) * 2199039102582826416417336721408000 < (10100631742161187545292971563857783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815096202411455640049818804420607 rfl
  have hInt84 : (10100631742161187545292971563857783 : Int) * 1099511627776 ≤ (5050279476771 : Int) * 2199039102582826416417336721408000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383942900171370776367517916987392 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.hi))) = N3.frac (5050279476771) 1099511627776 := root129_rup_cert (5050279476771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082F03.g.lo = N3.frac (1262569869191) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5050279476764 : Int) * 274877906944 = (1262569869191 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.lo))) = q11EdgeS000G003082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082F03.g.hi = N3.frac (5050279476771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5050279476771 : Int) * 1099511627776 = (5050279476771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F03AtanValue.hi))) = q11EdgeS000G003082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082F03.l.lo = N3.frac (3905539917165) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3905539917165 : Int) * 2199023255552 = (3905539917165 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.lo) = q11EdgeS000G003082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082F03.l.hi = N3.frac (3905539917167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3905539917167 : Int) * 2199023255552 = (3905539917167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F03LogValue.hi) = q11EdgeS000G003082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082F03.a.lo = N3.frac (107872778001) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (107872778001 : Int) * 68719476736 = (107872778001 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G003082F03AtanValue.lo = q11EdgeS000G003082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082F03.a.hi = N3.frac (862982224009) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (862982224009 : Int) * 549755813888 = (862982224009 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G003082F03AtanValue.hi = q11EdgeS000G003082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082F03_exact : edge (q11EdgeS000G003082X + frequencyEdge 3) q11EdgeS000G003082Y = q11EdgeS000G003082F03 := by
  rw [q11EdgeS000G003082F03U_exact]
  exact q11EdgeS000G003082F03AtU_exact

end Li2Lean.P0.Q11Data
end
