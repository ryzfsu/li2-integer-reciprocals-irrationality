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
def q11EdgeS000G003082F04U : Rat := ((34532156731891112818021 : Rat) / 5000036031976438645000)
def q11EdgeS000G003082F04LogArgument : Rat := ((1192470793332330910846825088553143327862356441 : Rat) / 25000360321062689776075068417449436025000000)
def q11EdgeS000G003082F04AtanArgument : Rat := ((34532156731891112818021 : Rat) / 30737215850000000000)
theorem q11EdgeS000G003082F04U_exact : q11EdgeS000G003082X + frequencyEdge 4 = q11EdgeS000G003082F04U := by
  have hBridge1 : q11EdgeS000G003082X = N3.frac (12031994587997138915521) (5000036031976438645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031994587997138915521 : Int) * 2 + (9 : Int) * 5000036031976438645000) * (5000036031976438645000 : Int) = (34532156731891112818021 : Int) * 5000036031976438645000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G003082X + frequencyEdge 4) = N3.frac (34532156731891112818021) (5000036031976438645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G003082F04U = N3.frac (34532156731891112818021) (5000036031976438645000) := rfl
  have hInt9 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34532156731891112818021 : Int) * 5000036031976438645000 = (34532156731891112818021 : Int) * 5000036031976438645000 := rfl
  have hBridge12 : (q11EdgeS000G003082X + frequencyEdge 4) = q11EdgeS000G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G003082F04LogArgument_exact : q11EdgeS000G003082F04U ^ 2 + q11EdgeS000G003082Y ^ 2 = q11EdgeS000G003082F04LogArgument := by
  have hBridge1 : q11EdgeS000G003082F04U = N3.frac (34532156731891112818021) (5000036031976438645000) := rfl
  have hInt2 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34532156731891112818021 : Int) * (34532156731891112818021 : Int) * (25000360321062689776075068417449436025000000 : Int) = (1192469848555892701355602588553143327862356441 : Int) * 5000036031976438645000 * 5000036031976438645000 := rfl
  have hBridge6 : (q11EdgeS000G003082F04U * q11EdgeS000G003082F04U) = N3.frac (1192469848555892701355602588553143327862356441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04U ^ 2) = (q11EdgeS000G003082F04U * q11EdgeS000G003082F04U) := pow_two q11EdgeS000G003082F04U
  have hBridge8 : (q11EdgeS000G003082F04U ^ 2) = N3.frac (1192469848555892701355602588553143327862356441) (25000360321062689776075068417449436025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1192469848555892701355602588553143327862356441 : Int) * 1000014412842507591043002736697977441 + (37791057528379648900000000000000 : Int) * 25000360321062689776075068417449436025000000) * (25000360321062689776075068417449436025000000 : Int) = (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 * 1000014412842507591043002736697977441 := rfl
  have hBridge21 : ((q11EdgeS000G003082F04U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G003082F04LogArgument = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := rfl
  have hInt23 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 = (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 := rfl
  have hBridge26 : ((q11EdgeS000G003082F04U ^ 2) + (q11EdgeS000G003082Y ^ 2)) = q11EdgeS000G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G003082F04AtanArgument_exact : q11EdgeS000G003082F04U / q11EdgeS000G003082Y = q11EdgeS000G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G003082F04U = N3.frac (34532156731891112818021) (5000036031976438645000) := rfl
  have hBridge2 : q11EdgeS000G003082Y = N3.frac (6147443170000000) (1000007206395287729) := rfl
  have hInt3 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6147443170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34532156731891112818021 : Int) * 1000007206395287729 * (30737215850000000000 : Int) = (34532156731891112818021 : Int) * 5000036031976438645000 * (6147443170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G003082F04U / q11EdgeS000G003082Y) = N3.frac (34532156731891112818021) (30737215850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G003082F04AtanArgument = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hInt10 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34532156731891112818021 : Int) * 30737215850000000000 = (34532156731891112818021 : Int) * 30737215850000000000 := rfl
  have hBridge13 : (q11EdgeS000G003082F04U / q11EdgeS000G003082Y) = q11EdgeS000G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G003082F04LogK : Int := 6
def q11EdgeS000G003082F04LogDown : Rat := ((409723939417 : Rat) / 549755813888)
def q11EdgeS000G003082F04LogUp : Rat := ((819447878835 : Rat) / 1099511627776)
def q11EdgeS000G003082F04LogY : Rat := ((-140031874471 : Rat) / 959479753305)
theorem q11EdgeS000G003082F04LogK_exact : logRed q11EdgeS000G003082F04LogArgument = q11EdgeS000G003082F04LogK := by
  have hBridge1 : q11EdgeS000G003082F04LogArgument = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := rfl
  have hInt2 : (25000360321062689776075068417449436025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4024067789608396937134869009766170067693161 : Int) * 1192470793332330910846825088553143327862356441 + (-191940565970748020476640112085419680275364576 : Int) * 25000360321062689776075068417449436025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G003082F04LogArgument.num = (1192470793332330910846825088553143327862356441 : Int) ∧ q11EdgeS000G003082F04LogArgument.den = (25000360321062689776075068417449436025000000 : Nat) := N3.canonical hInt2 (4024067789608396937134869009766170067693161) (-191940565970748020476640112085419680275364576) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1192470793332330910846825088553143327862356441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1192470793332330910846825088553143327862356441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1192470793332330910846825088553143327862356441 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1192470793332330910846825088553143327862356441 : Int) * 1 * (800011530274006072834402189358381952800000000 : Int) = (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (1192470793332330910846825088553143327862356441) (800011530274006072834402189358381952800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (800011530274006072834402189358381952800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800011530274006072834402189358381952799999999 rfl
  have hInt41 : (4 : Int) * 800011530274006072834402189358381952800000000 < (1192470793332330910846825088553143327862356441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377366258900968441202866508225902172387069322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1192470793332330910846825088553143327862356441 : Int) - (Nat.log2 25000360321062689776075068417449436025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G003082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G003082F04LogDown_exact : rdn (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK) = q11EdgeS000G003082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogArgument = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600023060548012145668804378716763905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192470793332330910846825088553143327862356441 : Int) * 1 * (1600023060548012145668804378716763905600000000 : Int) = (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK) = N3.frac (1192470793332330910846825088553143327862356441) (1600023060548012145668804378716763905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600023060548012145668804378716763905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819447878834 : Int) * 1600023060548012145668804378716763905600000000 ≤ (1192470793332330910846825088553143327862356441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 615944729902619292278567778679770848628105216 rfl
  have hInt18 : (1192470793332330910846825088553143327862356441 : Int) * 1099511627776 < ((819447878834 : Int)+1) * 1600023060548012145668804378716763905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984078330645392853390236600036993056971894783 rfl
  have hBridge19 : (rdn (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK)) = N3.frac (819447878834) 1099511627776 := root129_rdn_cert (819447878834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F04LogDown = N3.frac (409723939417) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819447878834 : Int) * 549755813888 = (409723939417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK)) = q11EdgeS000G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F04LogUp_exact : rup (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK) = q11EdgeS000G003082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogArgument = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := rfl
  have hInt10 : (25000360321062689776075068417449436025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1600023060548012145668804378716763905600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1192470793332330910846825088553143327862356441 : Int) * 1 * (1600023060548012145668804378716763905600000000 : Int) = (1192470793332330910846825088553143327862356441 : Int) * 25000360321062689776075068417449436025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK) = N3.frac (1192470793332330910846825088553143327862356441) (1600023060548012145668804378716763905600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1600023060548012145668804378716763905600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819447878835 : Int)-1) * 1600023060548012145668804378716763905600000000 < (1192470793332330910846825088553143327862356441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615944729902619292278567778679770848628105215 rfl
  have hInt18 : (1192470793332330910846825088553143327862356441 : Int) * 1099511627776 ≤ (819447878835 : Int) * 1600023060548012145668804378716763905600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984078330645392853390236600036993056971894784 rfl
  have hBridge19 : (rup (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK)) = N3.frac (819447878835) 1099511627776 := root129_rup_cert (819447878835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G003082F04LogUp = N3.frac (819447878835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819447878835 : Int) * 1099511627776 = (819447878835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G003082F04LogArgument / pow2z q11EdgeS000G003082F04LogK)) = q11EdgeS000G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G003082F04LogY_exact : logCoordinate q11EdgeS000G003082F04LogDown = q11EdgeS000G003082F04LogY := by
  have hBridge1 : q11EdgeS000G003082F04LogDown = N3.frac (409723939417) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409723939417 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140031874471 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G003082F04LogDown - (1 : Rat)) = N3.frac (-140031874471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409723939417 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959479753305 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G003082F04LogDown + (1 : Rat)) = N3.frac (959479753305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140031874471 : Int) * 549755813888 * (959479753305 : Int) = (-140031874471 : Int) * 549755813888 * (959479753305 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G003082F04LogDown - (1 : Rat)) / (q11EdgeS000G003082F04LogDown + (1 : Rat))) = N3.frac (-140031874471) (959479753305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G003082F04LogDown = ((q11EdgeS000G003082F04LogDown - (1 : Rat)) / (q11EdgeS000G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G003082F04LogDown = N3.frac (-140031874471) (959479753305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt23 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140031874471 : Int) * 959479753305 = (-140031874471 : Int) * 959479753305 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G003082F04LogDown = q11EdgeS000G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G003082F04LogH0 : Rat := ((17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244 : Rat) / 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375)
def q11EdgeS000G003082F04LogH1 : Rat := ((6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309 : Rat) / 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375)
def q11EdgeS000G003082F04LogH2 : Rat := ((4067071465548396572632123943775737013405734503205650910760441622293637024 : Rat) / 20025545686757287965683508358608995179391956009462303049621973386265609375)
def q11EdgeS000G003082F04LogH3 : Rat := ((3159904250466482381535648061277793672248911727389 : Rat) / 21752677925502775920935425353774895444099487199375)
def q11EdgeS000G003082F04LogH4 : Rat := ((381596137030933976163772 : Rat) / 3375538455674820080884425)
def q11EdgeS000G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F04LogP1 : Rat := ((19608925867861901529841 : Rat) / 920601397002223658423025)
def q11EdgeS000G003082F04LogP2 : Rat := ((384509973691303628096354988841436256213485281 : Rat) / 847506932162445815101380208588632290029850150625)
def q11EdgeS000G003082F04LogP3 : Rat := ((7539827569566302920493220568041217841334497394226750232588435770321 : Rat) / 780216065717816414247409416569181630365920364005024794141115846218140625)
def q11EdgeS000G003082F04LogP4 : Rat := ((147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961 : Rat) / 718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625)
def q11EdgeS000G003082F04LogP5 : Rat := ((2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201 : Rat) / 661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625)
def q11EdgeS000G003082F04LogP6 : Rat := ((56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041 : Rat) / 608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625)
theorem q11EdgeS000G003082F04LogH6_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 6 0 = q11EdgeS000G003082F04LogH6 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G003082F04LogH5_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 5 1 = q11EdgeS000G003082F04LogH5 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 920601397002223658423025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH6)) = q11EdgeS000G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 5 0 q11EdgeS000G003082F04LogH6 q11EdgeS000G003082F04LogH5 q11EdgeS000G003082F04LogH6_exact hBridge32
theorem q11EdgeS000G003082F04LogH4_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 4 2 = q11EdgeS000G003082F04LogH4 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH4 = N3.frac (381596137030933976163772) (3375538455674820080884425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10126615367024460242653275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (1 : Int) * (10126615367024460242653275 : Int) = (19608925867861901529841 : Int) * 920601397002223658423025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH5) = N3.frac (19608925867861901529841) (10126615367024460242653275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10126615367024460242653275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3375538455674820080884425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10126615367024460242653275 + (19608925867861901529841 : Int) * 9) * (3375538455674820080884425 : Int) = (381596137030933976163772 : Int) * 9 * 10126615367024460242653275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH5)) = N3.frac (381596137030933976163772) (3375538455674820080884425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3375538455674820080884425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3375538455674820080884425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (381596137030933976163772 : Int) * 3375538455674820080884425 = (381596137030933976163772 : Int) * 3375538455674820080884425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH5)) = q11EdgeS000G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 4 1 q11EdgeS000G003082F04LogH5 q11EdgeS000G003082F04LogH4 q11EdgeS000G003082F04LogH5_exact hBridge32
theorem q11EdgeS000G003082F04LogH3_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 3 3 = q11EdgeS000G003082F04LogH3 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH3 = N3.frac (3159904250466482381535648061277793672248911727389) (21752677925502775920935425353774895444099487199375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH4 = N3.frac (381596137030933976163772) (3375538455674820080884425) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3375538455674820080884425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3107525417928967988705060764824985063442783885625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (381596137030933976163772 : Int) * (3107525417928967988705060764824985063442783885625 : Int) = (7482690362502056118655328064686944115161120252 : Int) * 920601397002223658423025 * 3375538455674820080884425 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH4) = N3.frac (7482690362502056118655328064686944115161120252) (3107525417928967988705060764824985063442783885625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3107525417928967988705060764824985063442783885625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21752677925502775920935425353774895444099487199375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3107525417928967988705060764824985063442783885625 + (7482690362502056118655328064686944115161120252 : Int) * 7) * (21752677925502775920935425353774895444099487199375 : Int) = (3159904250466482381535648061277793672248911727389 : Int) * 7 * 3107525417928967988705060764824985063442783885625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH4)) = N3.frac (3159904250466482381535648061277793672248911727389) (21752677925502775920935425353774895444099487199375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21752677925502775920935425353774895444099487199375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21752677925502775920935425353774895444099487199375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3159904250466482381535648061277793672248911727389 : Int) * 21752677925502775920935425353774895444099487199375 = (3159904250466482381535648061277793672248911727389 : Int) * 21752677925502775920935425353774895444099487199375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH4)) = q11EdgeS000G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 3 2 q11EdgeS000G003082F04LogH4 q11EdgeS000G003082F04LogH3 q11EdgeS000G003082F04LogH4_exact hBridge32
theorem q11EdgeS000G003082F04LogH2_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 2 4 = q11EdgeS000G003082F04LogH2 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH2 = N3.frac (4067071465548396572632123943775737013405734503205650910760441622293637024) (20025545686757287965683508358608995179391956009462303049621973386265609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH3 = N3.frac (3159904250466482381535648061277793672248911727389) (21752677925502775920935425353774895444099487199375) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21752677925502775920935425353774895444099487199375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (3159904250466482381535648061277793672248911727389 : Int) * (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) = (61962328196938979495422272053937977527343301313190300836046945040515149 : Int) * 920601397002223658423025 * 21752677925502775920935425353774895444099487199375 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH3) = N3.frac (61962328196938979495422272053937977527343301313190300836046945040515149) (20025545686757287965683508358608995179391956009462303049621973386265609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20025545686757287965683508358608995179391956009462303049621973386265609375 + (61962328196938979495422272053937977527343301313190300836046945040515149 : Int) * 5) * (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) = (4067071465548396572632123943775737013405734503205650910760441622293637024 : Int) * 5 * 20025545686757287965683508358608995179391956009462303049621973386265609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH3)) = N3.frac (4067071465548396572632123943775737013405734503205650910760441622293637024) (20025545686757287965683508358608995179391956009462303049621973386265609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4067071465548396572632123943775737013405734503205650910760441622293637024 : Int) * 20025545686757287965683508358608995179391956009462303049621973386265609375 = (4067071465548396572632123943775737013405734503205650910760441622293637024 : Int) * 20025545686757287965683508358608995179391956009462303049621973386265609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH3)) = q11EdgeS000G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 2 3 q11EdgeS000G003082F04LogH3 q11EdgeS000G003082F04LogH2 q11EdgeS000G003082F04LogH3_exact hBridge32
theorem q11EdgeS000G003082F04LogH1_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 1 5 = q11EdgeS000G003082F04LogH1 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH1 = N3.frac (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309) (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH2 = N3.frac (4067071465548396572632123943775737013405734503205650910760441622293637024) (20025545686757287965683508358608995179391956009462303049621973386265609375) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20025545686757287965683508358608995179391956009462303049621973386265609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (4067071465548396572632123943775737013405734503205650910760441622293637024 : Int) * (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) = (79750902867234968011589040408230291868402467067715373458537761006357762512342157450305558433184 : Int) * 920601397002223658423025 * 20025545686757287965683508358608995179391956009462303049621973386265609375 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH2) = N3.frac (79750902867234968011589040408230291868402467067715373458537761006357762512342157450305558433184) (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 + (79750902867234968011589040408230291868402467067715373458537761006357762512342157450305558433184 : Int) * 3) * (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) = (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309 : Int) * 3 * 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH2)) = N3.frac (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309) (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309 : Int) * 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 = (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309 : Int) * 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH2)) = q11EdgeS000G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 1 4 q11EdgeS000G003082F04LogH2 q11EdgeS000G003082F04LogH1 q11EdgeS000G003082F04LogH2_exact hBridge32
theorem q11EdgeS000G003082F04LogH0_exact : hsum (q11EdgeS000G003082F04LogY ^ 2) 0 6 = q11EdgeS000G003082F04LogH0 := by
  have hBridge1 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt2 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge6 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge8 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G003082F04LogH0 = N3.frac (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244) (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G003082F04LogH1 = N3.frac (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309) (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375) := rfl
  have hInt19 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19608925867861901529841 : Int) * (6224932681187439526172107592535002138344220532826624690191111140363173645626938417162506610386309 : Int) * (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) = (122064243477835326201327156113248111226147468370475613517693292394231364832485441609817704036276044910553138067101346869 : Int) * 920601397002223658423025 * 18435545334960613674481555656380315539427454197276727950197720138070447649343788779136603155859375 := rfl
  have hBridge23 : ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH1) = N3.frac (122064243477835326201327156113248111226147468370475613517693292394231364832485441609817704036276044910553138067101346869) (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 + (122064243477835326201327156113248111226147468370475613517693292394231364832485441609817704036276044910553138067101346869 : Int) * 1) * (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) = (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244 : Int) * 1 * 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH1)) = N3.frac (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244) (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244 : Int) * 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 = (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244 : Int) * 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G003082F04LogY ^ 2) * q11EdgeS000G003082F04LogH1)) = q11EdgeS000G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 0 5 q11EdgeS000G003082F04LogH1 q11EdgeS000G003082F04LogH0 q11EdgeS000G003082F04LogH1_exact hBridge32
theorem q11EdgeS000G003082F04LogP0_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F04LogP0 := by
  have hBridge1 : q11EdgeS000G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G003082F04LogP1_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F04LogP1 := by
  have hBridge1 : q11EdgeS000G003082F04LogP1 = N3.frac (19608925867861901529841) (920601397002223658423025) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19608925867861901529841 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 1 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP0 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19608925867861901529841 : Int) * 920601397002223658423025 = (19608925867861901529841 : Int) * 920601397002223658423025 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP0 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 0 q11EdgeS000G003082F04LogP0 q11EdgeS000G003082F04LogP1 q11EdgeS000G003082F04LogP0_exact hBridge19
theorem q11EdgeS000G003082F04LogP2_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F04LogP2 := by
  have hBridge1 : q11EdgeS000G003082F04LogP2 = N3.frac (384509973691303628096354988841436256213485281) (847506932162445815101380208588632290029850150625) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP1 = N3.frac (19608925867861901529841) (920601397002223658423025) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847506932162445815101380208588632290029850150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19608925867861901529841 : Int) * (19608925867861901529841 : Int) * (847506932162445815101380208588632290029850150625 : Int) = (384509973691303628096354988841436256213485281 : Int) * 920601397002223658423025 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP1 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (384509973691303628096354988841436256213485281) (847506932162445815101380208588632290029850150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847506932162445815101380208588632290029850150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847506932162445815101380208588632290029850150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (384509973691303628096354988841436256213485281 : Int) * 847506932162445815101380208588632290029850150625 = (384509973691303628096354988841436256213485281 : Int) * 847506932162445815101380208588632290029850150625 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP1 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 1 q11EdgeS000G003082F04LogP1 q11EdgeS000G003082F04LogP2 q11EdgeS000G003082F04LogP1_exact hBridge19
theorem q11EdgeS000G003082F04LogP3_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F04LogP3 := by
  have hBridge1 : q11EdgeS000G003082F04LogP3 = N3.frac (7539827569566302920493220568041217841334497394226750232588435770321) (780216065717816414247409416569181630365920364005024794141115846218140625) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP2 = N3.frac (384509973691303628096354988841436256213485281) (847506932162445815101380208588632290029850150625) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (847506932162445815101380208588632290029850150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (780216065717816414247409416569181630365920364005024794141115846218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384509973691303628096354988841436256213485281 : Int) * (19608925867861901529841 : Int) * (780216065717816414247409416569181630365920364005024794141115846218140625 : Int) = (7539827569566302920493220568041217841334497394226750232588435770321 : Int) * 847506932162445815101380208588632290029850150625 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP2 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (7539827569566302920493220568041217841334497394226750232588435770321) (780216065717816414247409416569181630365920364005024794141115846218140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (780216065717816414247409416569181630365920364005024794141115846218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (780216065717816414247409416569181630365920364005024794141115846218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7539827569566302920493220568041217841334497394226750232588435770321 : Int) * 780216065717816414247409416569181630365920364005024794141115846218140625 = (7539827569566302920493220568041217841334497394226750232588435770321 : Int) * 780216065717816414247409416569181630365920364005024794141115846218140625 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP2 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 2 q11EdgeS000G003082F04LogP2 q11EdgeS000G003082F04LogP3 q11EdgeS000G003082F04LogP2_exact hBridge19
theorem q11EdgeS000G003082F04LogP4_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F04LogP4 := by
  have hBridge1 : q11EdgeS000G003082F04LogP4 = N3.frac (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961) (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP3 = N3.frac (7539827569566302920493220568041217841334497394226750232588435770321) (780216065717816414247409416569181630365920364005024794141115846218140625) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (780216065717816414247409416569181630365920364005024794141115846218140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7539827569566302920493220568041217841334497394226750232588435770321 : Int) * (19608925867861901529841 : Int) * (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 : Int) = (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961 : Int) * 780216065717816414247409416569181630365920364005024794141115846218140625 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP3 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961) (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961 : Int) * 718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 = (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961 : Int) * 718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP3 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 3 q11EdgeS000G003082F04LogP3 q11EdgeS000G003082F04LogP4 q11EdgeS000G003082F04LogP3_exact hBridge19
theorem q11EdgeS000G003082F04LogP5_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F04LogP5 := by
  have hBridge1 : q11EdgeS000G003082F04LogP5 = N3.frac (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201) (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP4 = N3.frac (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961) (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147847919868087008226163702534855403048989700443287966008244508648429303157071837203648961 : Int) * (19608925867861901529841 : Int) * (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 : Int) = (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201 : Int) * 718268000063400532772008661936895410627043670023768621436274810574173285039368393992335187890625 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP4 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201) (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201 : Int) * 661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 = (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201 : Int) * 661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP4 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 4 q11EdgeS000G003082F04LogP4 q11EdgeS000G003082F04LogP5 q11EdgeS000G003082F04LogP4_exact hBridge19
theorem q11EdgeS000G003082F04LogP6_exact : (q11EdgeS000G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F04LogP6 := by
  have hBridge1 : q11EdgeS000G003082F04LogP6 = N3.frac (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041) (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625) := rfl
  have hBridge2 : q11EdgeS000G003082F04LogP5 = N3.frac (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201) (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625) := rfl
  have hBridge3 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hInt4 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge8 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge10 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge9.trans hBridge8
  have hInt11 : (661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2899138900410904911730776984116446828889341526752619641870404694659501719620359284132658845744335725953430145201 : Int) * (19608925867861901529841 : Int) * (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 : Int) = (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041 : Int) * 661238524280359801728785758503929390479209285794747707852701598887504763383133640268793907012393881150967084263681640625 * 920601397002223658423025 := rfl
  have hBridge15 : (q11EdgeS000G003082F04LogP5 * (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041) (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041 : Int) * 608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 = (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041 : Int) * 608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 := rfl
  have hBridge19 : (q11EdgeS000G003082F04LogP5 * (q11EdgeS000G003082F04LogY ^ 2)) = q11EdgeS000G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04LogY ^ 2) 5 q11EdgeS000G003082F04LogP5 q11EdgeS000G003082F04LogP6 q11EdgeS000G003082F04LogP5_exact hBridge19
def q11EdgeS000G003082F04LogPositive : QI := ⟨((4249494236009 : Rat) / 1099511627776), ((531186779509 : Rat) / 137438953472)⟩
theorem q11EdgeS000G003082F04LogPositive_exact : logPos q11EdgeS000G003082F04LogArgument q11EdgeS000G003082F04LogK = q11EdgeS000G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G003082F04LogArgument q11EdgeS000G003082F04LogK q11EdgeS000G003082F04LogDown q11EdgeS000G003082F04LogUp q11EdgeS000G003082F04LogY q11EdgeS000G003082F04LogH0 q11EdgeS000G003082F04LogP6 q11EdgeS000G003082F04LogPositive
    q11EdgeS000G003082F04LogDown_exact q11EdgeS000G003082F04LogUp_exact q11EdgeS000G003082F04LogY_exact q11EdgeS000G003082F04LogH0_exact q11EdgeS000G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04LogDown = N3.frac (409723939417) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G003082F04LogUp = N3.frac (819447878835) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G003082F04LogY = N3.frac (-140031874471) (959479753305) := rfl
  have hBridge7 : q11EdgeS000G003082F04LogH0 = N3.frac (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244) (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375) := rfl
  have hBridge8 : q11EdgeS000G003082F04LogP6 = N3.frac (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041) (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409723939417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409723939416 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959479753305 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959479753304 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140031874471 : Int) * 1 < (0 : Int) * 959479753305 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140031874470 rfl
  have hBridge16 : q11EdgeS000G003082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G003082F04LogY) = N3.frac (140031874471) (959479753305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140031874471) (959479753305))
  have hInt18 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140031874471 : Int) * (17093853033340403570573494957714102466859185803769000115070367663840186958332915541842194650687718994452041634168263456244 : Int) * (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) = (-2393684282190445970607027835398372649745656944106645862794718280034686585954446136582691149416250360052430639545515972796816409146924 : Int) * 959479753305 * 16971788789862568244372167801600854355633038335398524501552674371445955593500430100232376946651442949541488496101162109375 := rfl
  have hBridge22 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0) = N3.frac (-2393684282190445970607027835398372649745656944106645862794718280034686585954446136582691149416250360052430639545515972796816409146924) (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2393684282190445970607027835398372649745656944106645862794718280034686585954446136582691149416250360052430639545515972796816409146924 : Int) * (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) = (-4787368564380891941214055670796745299491313888213291725589436560069373171908892273165382298832500720104861279091031945593632818293848 : Int) * 1 * 16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) = N3.frac (-4787368564380891941214055670796745299491313888213291725589436560069373171908892273165382298832500720104861279091031945593632818293848) (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584070931366833167979902369075359915822479903076973573539017652050380157041593311798912904300694217054645340918528491711017289386297580688460438697509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140031874471 : Int) * (56848999778792102506000698030789180112871889624045572422292068376949427372183457601190054612526473941318423806169027584737268664443041 : Int) * (584070931366833167979902369075359915822479903076973573539017652050380157041593311798912904300694217054645340918528491711017289386297580688460438697509765625 : Int) = (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 959479753305 * 608737109204188021748307827442113860273021494069715943081244247381842002861035360405668841015100837198218173941052353461174413735272832275390625 := rfl
  have hBridge32 : ((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) = N3.frac (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311) (584070931366833167979902369075359915822479903076973573539017652050380157041593311798912904300694217054645340918528491711017289386297580688460438697509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959479753305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140031874471 : Int) * (-140031874471 : Int) * (920601397002223658423025 : Int) = (19608925867861901529841 : Int) * 959479753305 * 959479753305 := rfl
  have hBridge37 : (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) = N3.frac (19608925867861901529841) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G003082F04LogY ^ 2) = (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogY) := pow_two q11EdgeS000G003082F04LogY
  have hBridge39 : (q11EdgeS000G003082F04LogY ^ 2) = N3.frac (19608925867861901529841) (920601397002223658423025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 920601397002223658423025 - (19608925867861901529841 : Int) * 1) * (920601397002223658423025 : Int) = (900992471134361756893184 : Int) * 1 * 920601397002223658423025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2)) = N3.frac (900992471134361756893184) (920601397002223658423025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (584070931366833167979902369075359915822479903076973573539017652050380157041593311798912904300694217054645340918528491711017289386297580688460438697509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (920601397002223658423025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (571630146862225660690292330023638257548970590096264404850400230818092342734444246609071008446558370708049422869432904441974647807767256507403468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900992471134361756893184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 920601397002223658423025 * (571630146862225660690292330023638257548970590096264404850400230818092342734444246609071008446558370708049422869432904441974647807767256507403468800000000000 : Int) = (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 584070931366833167979902369075359915822479903076973573539017652050380157041593311798912904300694217054645340918528491711017289386297580688460438697509765625 * (900992471134361756893184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))) = N3.frac (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311) (571630146862225660690292330023638257548970590096264404850400230818092342734444246609071008446558370708049422869432904441974647807767256507403468800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (571630146862225660690292330023638257548970590096264404850400230818092342734444246609071008446558370708049422869432904441974647807767256507403468800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * (285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 : Int) = (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 1 * 571630146862225660690292330023638257548970590096264404850400230818092342734444246609071008446558370708049422869432904441974647807767256507403468800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2)))) = N3.frac (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311) (285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G003082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G003082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G003082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((819447878835 : Int) * 549755813888 - (409723939417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819447878834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409723939417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (819447878834 : Int) = (1 : Int) * 1099511627776 * (409723939417 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) / q11EdgeS000G003082F04LogDown) = N3.frac (1) (819447878834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4787368564380891941214055670796745299491313888213291725589436560069373171908892273165382298832500720104861279091031945593632818293848 : Int) * 285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 - (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375) * (4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000 : Int) = (-1294014910038344848763872762969889585444939347674681709680056019644078447785231856746349580342793901952997716679593742411510309590863416664484724907617296799 : Int) * 16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 * 285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) = N3.frac (-1294014910038344848763872762969889585444939347674681709680056019644078447785231856746349580342793901952997716679593742411510309590863416664484724907617296799) (4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G003082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1294014910038344848763872762969889585444939347674681709680056019644078447785231856746349580342793901952997716679593742411510309590863416664484724907617296799 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000) * (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Int) = (830640907589563549014658515007915250006566506059245948366531539626520862377267418546904534575348947229090299814178102474704052295273511154754352906251686937917474749 : Int) * 4401552130839137587315250941182014583127073543741235917348081777299311039055220698889846765038499454451980556094633364203204788119807875107006709760000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogK : Rat) * L2.lo)) = N3.frac (830640907589563549014658515007915250006566506059245948366531539626520862377267418546904534575348947229090299814178102474704052295273511154754352906251686937917474749) (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4787368564380891941214055670796745299491313888213291725589436560069373171908892273165382298832500720104861279091031945593632818293848 : Int) * 285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 + (7960672000825722466126454270885847362630686059138916980621742321059930923696925331992596507714941743114954142665039306154065521134689738441506311 : Int) * 16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375) * (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) = (-6470074548965780755692202555065973969508276244528282895292886883204643921482929921482421400587109647576887554958265774087135494806590993067681404818094512101 : Int) * 16284087721241901463963934516888051921220022359155784137610758095377961408991777533982357455946895627048348945101638475026938427734375 * 285815073431112830345146165011819128774485295048132202425200115409046171367222123304535504223279185354024711434716452220987323903883628253701734400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) = N3.frac (-6470074548965780755692202555065973969508276244528282895292886883204643921482929921482421400587109647576887554958265774087135494806590993067681404818094512101) (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819447878834 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6470074548965780755692202555065973969508276244528282895292886883204643921482929921482421400587109647576887554958265774087135494806590993067681404818094512101 : Int) * 819447878834 + (1 : Int) * 22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000) * (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) = (-6470074548938923939996357768649623394939244663333483548942949145333178793957522333766285810888026734073806462824800914542812562334428683973489481618094512101 : Int) * 22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 * 819447878834 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) / q11EdgeS000G003082F04LogDown)) = N3.frac (-6470074548938923939996357768649623394939244663333483548942949145333178793957522333766285810888026734073806462824800914542812562334428683973489481618094512101) (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G003082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6470074548938923939996357768649623394939244663333483548942949145333178793957522333766285810888026734073806462824800914542812562334428683973489481618094512101 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000) * (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Int) = (830640907601797926982969575653667190044700388903732134274257547040577996385949834594604157837044253837077385004845317134355403880261083423065195548474208501855074371 : Int) * 22007760654195687936576254705910072915635367718706179586740408886496555195276103494449233825192497272259902780473166821016023940599039375535033548800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) / q11EdgeS000G003082F04LogDown)) + ((q11EdgeS000G003082F04LogK : Rat) * L2.hi)) = N3.frac (830640907601797926982969575653667190044700388903732134274257547040577996385949834594604157837044253837077385004845317134355403880261083423065195548474208501855074371) (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4249494236009 : Int) * 214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 ≤ (830640907589563549014658515007915250006566506059245948366531539626520862377267418546904534575348947229090299814178102474704052295273511154754352906251686937917474749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58497118306561726386545870639948857573789931053632744751810490488853485366633489070407823282656236665604490397177998715696802045767668733332823855599716828367028224 rfl
  have hInt115 : (830640907589563549014658515007915250006566506059245948366531539626520862377267418546904534575348947229090299814178102474704052295273511154754352906251686937917474749 : Int) * 1099511627776 < ((4249494236009 : Int)+1) * 214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156422419332068038619081616722454198242961706824357290274951315043339436462234709117572975791489244508808622693380271020787806749144825168376488144400283171632971775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogK : Rat) * L2.lo))) = N3.frac (4249494236009) 1099511627776 := root129_rdn_cert (4249494236009 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4249494236072 : Int)-1) * 214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 < (830640907601797926982969575653667190044700388903732134274257547040577996385949834594604157837044253837077385004845317134355403880261083423065195548474208501855074371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185326619476042332153410945009492436695475716367825119531982385644663717611482434184159278572925564628083992731832684901814246222084262327632951027891137303749328895 rfl
  have hInt119 : (830640907601797926982969575653667190044700388903732134274257547040577996385949834594604157837044253837077385004845317134355403880261083423065195548474208501855074371 : Int) * 1099511627776 ≤ (4249494236072 : Int) * 214919537638629765005627487362403055816751637877990035026761805532192921828868198187980799074145481174413113090558269736484608794912493901709312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29592918162587432852216542352910619121275921510164915494779419887529204217385764003821520501219916546329120358725584834670362572828231574076360972108862696250671104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) / q11EdgeS000G003082F04LogDown)) + ((q11EdgeS000G003082F04LogK : Rat) * L2.hi))) = N3.frac (4249494236072) 1099511627776 := root129_rup_cert (4249494236072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G003082F04LogPositive.lo = N3.frac (4249494236009) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G003082F04LogPositive.hi = N3.frac (531186779509) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4249494236009 : Int) * 1099511627776 = (4249494236009 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogK : Rat) * L2.lo))) = q11EdgeS000G003082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4249494236072 : Int) * 137438953472 = (531186779509 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G003082F04LogY * q11EdgeS000G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G003082F04LogY) * q11EdgeS000G003082F04LogP6) / ((1 : Rat) - (q11EdgeS000G003082F04LogY ^ 2))))) + ((q11EdgeS000G003082F04LogUp - q11EdgeS000G003082F04LogDown) / q11EdgeS000G003082F04LogDown)) + ((q11EdgeS000G003082F04LogK : Rat) * L2.hi))) = q11EdgeS000G003082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G003082F04LogValue : QI := ⟨((4249494236009 : Rat) / 1099511627776), ((531186779509 : Rat) / 137438953472)⟩
theorem q11EdgeS000G003082F04LogValue_exact : logI q11EdgeS000G003082F04LogArgument = q11EdgeS000G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G003082F04LogArgument q11EdgeS000G003082F04LogK q11EdgeS000G003082F04LogPositive q11EdgeS000G003082F04LogValue q11EdgeS000G003082F04LogK_exact q11EdgeS000G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04LogArgument = N3.frac (1192470793332330910846825088553143327862356441) (25000360321062689776075068417449436025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25000360321062689776075068417449436025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25000360321062689776075068417449436024999999 rfl
  have hInt7 : (0 : Int) * 25000360321062689776075068417449436025000000 < (1192470793332330910846825088553143327862356441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192470793332330910846825088553143327862356440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F04LogPositive.lo = N3.frac (4249494236009) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G003082F04LogPositive.hi = N3.frac (531186779509) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G003082F04LogValue.lo = N3.frac (4249494236009) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G003082F04LogValue.hi = N3.frac (531186779509) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4249494236009 : Int) * 1099511627776 = (4249494236009 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G003082F04LogPositive.lo = q11EdgeS000G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531186779509 : Int) * 137438953472 = (531186779509 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G003082F04LogPositive.hi = q11EdgeS000G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G003082F04AtanMagnitude : Rat := ((34532156731891112818021 : Rat) / 30737215850000000000)
def q11EdgeS000G003082F04AtanReduced : Rat := ((30737215850000000000 : Rat) / 34532156731891112818021)
def q11EdgeS000G003082F04AtanRatio : Rat := ((30737215850000000000 : Rat) / 34532156731891112818021)
def q11EdgeS000G003082F04AtanDown : Rat := ((978679857 : Rat) / 1099511627776)
def q11EdgeS000G003082F04AtanUp : Rat := ((489339929 : Rat) / 549755813888)
def q11EdgeS000G003082F04AtanIndex : Nat := 0
theorem q11EdgeS000G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G003082F04AtanArgument = q11EdgeS000G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G003082F04AtanArgument = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (0 : Int) * 30737215850000000000 ≤ (34532156731891112818021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532156731891112818021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G003082F04AtanMagnitude = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532156731891112818021 : Int) * 30737215850000000000 = (34532156731891112818021 : Int) * 30737215850000000000 := rfl
  have hBridge11 : q11EdgeS000G003082F04AtanArgument = q11EdgeS000G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G003082F04AtanMagnitude = q11EdgeS000G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G003082F04AtanMagnitude = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt5 : (1 : Int) * 30737215850000000000 < (34532156731891112818021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34501419516041112818020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30737215850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30737215850000000000 * (34532156731891112818021 : Int) = (30737215850000000000 : Int) * 1 * (34532156731891112818021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G003082F04AtanMagnitude) = N3.frac (30737215850000000000) (34532156731891112818021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G003082F04AtanReduced = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hInt14 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30737215850000000000 : Int) * 34532156731891112818021 = (30737215850000000000 : Int) * 34532156731891112818021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G003082F04AtanMagnitude) = q11EdgeS000G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G003082F04AtanIndex_exact : atIdx q11EdgeS000G003082F04AtanReduced = q11EdgeS000G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G003082F04AtanReduced = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34532156731891112818021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34532156731891112818020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (30737215850000000000 : Int) * 8 < (1 : Int) * 34532156731891112818021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34286259005091112818020 rfl
  have hBridge13 : q11EdgeS000G003082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G003082F04AtanIndex]
theorem q11EdgeS000G003082F04AtanRatio_exact : (q11EdgeS000G003082F04AtanReduced - (q11EdgeS000G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G003082F04AtanReduced * ((q11EdgeS000G003082F04AtanIndex : Rat) / 4)) = q11EdgeS000G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G003082F04AtanReduced = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G003082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G003082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G003082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30737215850000000000 : Int) * 1 - (0 : Int) * 34532156731891112818021) * (34532156731891112818021 : Int) = (30737215850000000000 : Int) * 34532156731891112818021 * 1 := rfl
  have hBridge16 : (q11EdgeS000G003082F04AtanReduced - ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (30737215850000000000) (34532156731891112818021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30737215850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34532156731891112818021 * 1 := rfl
  have hBridge22 : (q11EdgeS000G003082F04AtanReduced * ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G003082F04AtanReduced * ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (30737215850000000000 : Int) * 1 * (34532156731891112818021 : Int) = (30737215850000000000 : Int) * 34532156731891112818021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F04AtanReduced - ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F04AtanReduced * ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (30737215850000000000) (34532156731891112818021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G003082F04AtanRatio = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hInt35 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34532156731891112818021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (30737215850000000000 : Int) * 34532156731891112818021 = (30737215850000000000 : Int) * 34532156731891112818021 := rfl
  have hBridge38 : ((q11EdgeS000G003082F04AtanReduced - ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G003082F04AtanReduced * ((q11EdgeS000G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G003082F04AtanDown_exact : rdn q11EdgeS000G003082F04AtanRatio = q11EdgeS000G003082F04AtanDown := by
  have hBridge1 : q11EdgeS000G003082F04AtanRatio = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hInt2 : 0 < (34532156731891112818021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (978679857 : Int) * 34532156731891112818021 ≤ (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20266985817288340697003 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 < ((978679857 : Int)+1) * 34532156731891112818021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14265170914602772121017 rfl
  have hBridge5 : (rdn q11EdgeS000G003082F04AtanRatio) = N3.frac (978679857) 1099511627776 := root129_rdn_cert (978679857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (978679857 : Int) * 1099511627776 = (978679857 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G003082F04AtanRatio) = q11EdgeS000G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G003082F04AtanUp_exact : rup q11EdgeS000G003082F04AtanRatio = q11EdgeS000G003082F04AtanUp := by
  have hBridge1 : q11EdgeS000G003082F04AtanRatio = N3.frac (30737215850000000000) (34532156731891112818021) := rfl
  have hInt2 : 0 < (34532156731891112818021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((978679858 : Int)-1) * 34532156731891112818021 < (30737215850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20266985817288340697002 rfl
  have hInt4 : (30737215850000000000 : Int) * 1099511627776 ≤ (978679858 : Int) * 34532156731891112818021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14265170914602772121018 rfl
  have hBridge5 : (rup q11EdgeS000G003082F04AtanRatio) = N3.frac (978679858) 1099511627776 := root129_rup_cert (978679858 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G003082F04AtanUp = N3.frac (489339929) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (978679858 : Int) * 549755813888 = (489339929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G003082F04AtanRatio) = q11EdgeS000G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G003082F04AtanH0 : Rat := ((994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G003082F04AtanH1 : Rat := ((822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G003082F04AtanH2 : Rat := ((136047146996391827809506264708145980419704990769724534221261204882656703357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G003082F04AtanH3 : Rat := ((16076508103942775147549415725699462077967855968071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G003082F04AtanH4 : Rat := ((13298175395432558443903895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G003082F04AtanP1 : Rat := ((957814262497540449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G003082F04AtanP2 : Rat := ((917408161443707320195713774391121601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G003082F04AtanP3 : Rat := ((878706621562429049998221912696428834800116804975138849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G003082F04AtanP4 : Rat := ((841637734683523354482852053688317194084213798234057485402240454768803201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G003082F04AtanP5 : Rat := ((806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G003082F04AtanP6 : Rat := ((772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G003082F04AtanH6_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 6 0 = q11EdgeS000G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G003082F04AtanH5_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 5 1 = q11EdgeS000G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-957814262497540449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH6)) = q11EdgeS000G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 5 0 q11EdgeS000G003082F04AtanH6 q11EdgeS000G003082F04AtanH5 q11EdgeS000G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5316b33c0b62a2ca : q11EdgeS000G003082F04AtanH4 = N3.frac (13298175395432558443903895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanH4_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 4 2 = q11EdgeS000G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH4 = N3.frac (13298175395432558443903895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5316b33c0b62a2ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-957814262497540449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-957814262497540449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH5) = N3.frac (-957814262497540449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-957814262497540449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298175395432558443903895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH5)) = N3.frac (13298175395432558443903895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298175395432558443903895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298175395432558443903895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH5)) = q11EdgeS000G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 4 1 q11EdgeS000G003082F04AtanH5 q11EdgeS000G003082F04AtanH4 q11EdgeS000G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07d81a8e35dd3637 : q11EdgeS000G003082F04AtanH3 = N3.frac (16076508103942775147549415725699462077967855968071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanH3_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 3 3 = q11EdgeS000G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH3 = N3.frac (16076508103942775147549415725699462077967855968071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07d81a8e35dd3637
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH4 = N3.frac (13298175395432558443903895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5316b33c0b62a2ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-957814262497540449 : Int) * (13298175395432558443903895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1415242450993241588204882807305463914572095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH4) = N3.frac (-1415242450993241588204882807305463914572095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1415242450993241588204882807305463914572095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076508103942775147549415725699462077967855968071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH4)) = N3.frac (16076508103942775147549415725699462077967855968071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076508103942775147549415725699462077967855968071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076508103942775147549415725699462077967855968071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH4)) = q11EdgeS000G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 3 2 q11EdgeS000G003082F04AtanH4 q11EdgeS000G003082F04AtanH3 q11EdgeS000G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50488df87448cfcb : q11EdgeS000G003082F04AtanH2 = N3.frac (136047146996391827809506264708145980419704990769724534221261204882656703357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanH2_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 2 4 = q11EdgeS000G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH2 = N3.frac (136047146996391827809506264708145980419704990769724534221261204882656703357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50488df87448cfcb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH3 = N3.frac (16076508103942775147549415725699462077967855968071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_07d81a8e35dd3637
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-957814262497540449 : Int) * (16076508103942775147549415725699462077967855968071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15398308753113681528569811749059802253857939625110820494523375003879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH3) = N3.frac (-15398308753113681528569811749059802253857939625110820494523375003879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15398308753113681528569811749059802253857939625110820494523375003879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136047146996391827809506264708145980419704990769724534221261204882656703357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH3)) = N3.frac (136047146996391827809506264708145980419704990769724534221261204882656703357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136047146996391827809506264708145980419704990769724534221261204882656703357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136047146996391827809506264708145980419704990769724534221261204882656703357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH3)) = q11EdgeS000G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 2 3 q11EdgeS000G003082F04AtanH3 q11EdgeS000G003082F04AtanH2 q11EdgeS000G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e2fecf8db98b738 : q11EdgeS000G003082F04AtanH1 = N3.frac (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanH1_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 1 5 = q11EdgeS000G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH1 = N3.frac (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e2fecf8db98b738
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH2 = N3.frac (136047146996391827809506264708145980419704990769724534221261204882656703357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50488df87448cfcb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-957814262497540449 : Int) * (136047146996391827809506264708145980419704990769724534221261204882656703357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-130307897765243513817947110904081921035169991047385746243540646026674792148835886035101587293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH2) = N3.frac (-130307897765243513817947110904081921035169991047385746243540646026674792148835886035101587293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-130307897765243513817947110904081921035169991047385746243540646026674792148835886035101587293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH2)) = N3.frac (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH2)) = q11EdgeS000G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 1 4 q11EdgeS000G003082F04AtanH2 q11EdgeS000G003082F04AtanH1 q11EdgeS000G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ba48441f31f2f21 : q11EdgeS000G003082F04AtanH0 = N3.frac (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanH0_exact : hsum (-q11EdgeS000G003082F04AtanDown ^ 2) 0 6 = q11EdgeS000G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge8 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (-957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G003082F04AtanH0 = N3.frac (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ba48441f31f2f21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G003082F04AtanH1 = N3.frac (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e2fecf8db98b738
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-957814262497540449 : Int) * (822354617905857085991541903033944851876278135597338174272372288389616514401170165251182298165819881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-262554327286981725375520940130198939295466680532554102863034056275156022288232153759817462563212053785072240681955523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH1) = N3.frac (-262554327286981725375520940130198939295466680532554102863034056275156022288232153759817462563212053785072240681955523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-262554327286981725375520940130198939295466680532554102863034056275156022288232153759817462563212053785072240681955523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH1)) = N3.frac (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G003082F04AtanDown ^ 2)) * q11EdgeS000G003082F04AtanH1)) = q11EdgeS000G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G003082F04AtanDown ^ 2) 0 5 q11EdgeS000G003082F04AtanH1 q11EdgeS000G003082F04AtanH0 q11EdgeS000G003082F04AtanH1_exact hBridge33
theorem q11EdgeS000G003082F04AtanP0_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2bda30a6c15cfdc : q11EdgeS000G003082F04AtanP1 = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP1_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP1 = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2bda30a6c15cfdc
  have hBridge2 : q11EdgeS000G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP0 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (957814262497540449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (957814262497540449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP0 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 0 q11EdgeS000G003082F04AtanP0 q11EdgeS000G003082F04AtanP1 q11EdgeS000G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8560276d011f424b : q11EdgeS000G003082F04AtanP2 = N3.frac (917408161443707320195713774391121601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP2_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP2 = N3.frac (917408161443707320195713774391121601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8560276d011f424b
  have hBridge2 : q11EdgeS000G003082F04AtanP1 = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2bda30a6c15cfdc
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (957814262497540449 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (917408161443707320195713774391121601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP1 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (917408161443707320195713774391121601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (917408161443707320195713774391121601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (917408161443707320195713774391121601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP1 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 1 q11EdgeS000G003082F04AtanP1 q11EdgeS000G003082F04AtanP2 q11EdgeS000G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7658c0e4d9ae34e5 : q11EdgeS000G003082F04AtanP3 = N3.frac (878706621562429049998221912696428834800116804975138849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP3_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP3 = N3.frac (878706621562429049998221912696428834800116804975138849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7658c0e4d9ae34e5
  have hBridge2 : q11EdgeS000G003082F04AtanP2 = N3.frac (917408161443707320195713774391121601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8560276d011f424b
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (917408161443707320195713774391121601 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (878706621562429049998221912696428834800116804975138849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP2 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (878706621562429049998221912696428834800116804975138849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (878706621562429049998221912696428834800116804975138849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (878706621562429049998221912696428834800116804975138849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP2 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 2 q11EdgeS000G003082F04AtanP2 q11EdgeS000G003082F04AtanP3 q11EdgeS000G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_520b22f86faf100b : q11EdgeS000G003082F04AtanP4 = N3.frac (841637734683523354482852053688317194084213798234057485402240454768803201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP4_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP4 = N3.frac (841637734683523354482852053688317194084213798234057485402240454768803201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_520b22f86faf100b
  have hBridge2 : q11EdgeS000G003082F04AtanP3 = N3.frac (878706621562429049998221912696428834800116804975138849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7658c0e4d9ae34e5
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (878706621562429049998221912696428834800116804975138849 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (841637734683523354482852053688317194084213798234057485402240454768803201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP3 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (841637734683523354482852053688317194084213798234057485402240454768803201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (841637734683523354482852053688317194084213798234057485402240454768803201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (841637734683523354482852053688317194084213798234057485402240454768803201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP3 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 3 q11EdgeS000G003082F04AtanP3 q11EdgeS000G003082F04AtanP4 q11EdgeS000G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90974bc835c22b96 : q11EdgeS000G003082F04AtanP5 = N3.frac (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP5_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP5 = N3.frac (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90974bc835c22b96
  have hBridge2 : q11EdgeS000G003082F04AtanP4 = N3.frac (841637734683523354482852053688317194084213798234057485402240454768803201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_520b22f86faf100b
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (841637734683523354482852053688317194084213798234057485402240454768803201 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP4 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP4 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 4 q11EdgeS000G003082F04AtanP4 q11EdgeS000G003082F04AtanP5 q11EdgeS000G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6bbbe8e29aee7a73 : q11EdgeS000G003082F04AtanP6 = N3.frac (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanP6_exact : (q11EdgeS000G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G003082F04AtanP6 = N3.frac (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bbbe8e29aee7a73
  have hBridge2 : q11EdgeS000G003082F04AtanP5 = N3.frac (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90974bc835c22b96
  have hBridge3 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (978679857 : Int) * (978679857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (957814262497540449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G003082F04AtanDown ^ 2) = (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanDown) := pow_two q11EdgeS000G003082F04AtanDown
  have hBridge10 : (q11EdgeS000G003082F04AtanDown ^ 2) = N3.frac (957814262497540449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (806132626135999541743540414150044284866339447804850550631491082709767280060687197818177249 : Int) * (957814262497540449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G003082F04AtanP5 * (q11EdgeS000G003082F04AtanDown ^ 2)) = N3.frac (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G003082F04AtanP5 * (q11EdgeS000G003082F04AtanDown ^ 2)) = q11EdgeS000G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G003082F04AtanDown ^ 2) 5 q11EdgeS000G003082F04AtanP5 q11EdgeS000G003082F04AtanP6 q11EdgeS000G003082F04AtanP5_exact hBridge19
def q11EdgeS000G003082F04AtanSeries : QI := ⟨((15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Rat) / (5005 * 2 ^ 520)), ((15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G003082F04AtanShifted : QI := ⟨((15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Rat) / (5005 * 2 ^ 520)), ((15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G003082F04AtanPositive : QI := ⟨((514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G003082F04AtanValue : QI := ⟨((1726130146579 : Rat) / 1099511627776), ((1726130146581 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec0411bbb7fcb2c4 : q11EdgeS000G003082F04AtanSeries.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_732625e201d485c7 : q11EdgeS000G003082F04AtanSeries.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanSeries_exact : atser q11EdgeS000G003082F04AtanRatio = q11EdgeS000G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G003082F04AtanRatio q11EdgeS000G003082F04AtanDown q11EdgeS000G003082F04AtanUp q11EdgeS000G003082F04AtanH0 q11EdgeS000G003082F04AtanP6 q11EdgeS000G003082F04AtanSeries
    q11EdgeS000G003082F04AtanDown_exact q11EdgeS000G003082F04AtanUp_exact q11EdgeS000G003082F04AtanH0_exact q11EdgeS000G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04AtanDown = N3.frac (978679857) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G003082F04AtanUp = N3.frac (489339929) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G003082F04AtanH0 = N3.frac (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9ba48441f31f2f21
  have hBridge7 : q11EdgeS000G003082F04AtanP6 = N3.frac (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6bbbe8e29aee7a73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (978679857 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978679857 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G003082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (978679857 : Int) * (994165940509132520035803505700219441417997434772570519885700989234093059320461571700259701195390501890768936137267102994237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (972970180491748321902689809838789447795585606689586143924153500488380734820441848165605411228767505449615972038862700729204138984109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) = N3.frac (972970180491748321902689809838789447795585606689586143924153500488380734820441848165605411228767505449615972038862700729204138984109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (978679857 : Int) * (772125326777657901468681702109174364482429673702972884020632672684326014373988172797968507587132966829044801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) = N3.frac (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat)) = N3.frac (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((972970180491748321902689809838789447795585606689586143924153500488380734820441848165605411228767505449615972038862700729204138984109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) - ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat))) = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((972970180491748321902689809838789447795585606689586143924153500488380734820441848165605411228767505449615972038862700729204138984109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (755663504396836505804289498198723365419730152072182162608190369152223989888914689473607108895878707016235309289273457 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15291234047850546784016814792726470004349818851112479988165181011392178035972860248623097883004615031532647044432066740164140601287618686962071080090076324337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) + ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat))) = N3.frac (15291234047850546784016814792726470004349818851112479988165181011392178035972860248623097883004615031532647044432066740164140601287618686962071080090076324337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((489339929 : Int) * 1099511627776 - (978679857 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G003082F04AtanUp - q11EdgeS000G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15291234047850546784016814792726470004349818851112479988165181011392178035972860248623097883004615031532647044432066740164140601287618686962071080090076324337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) + ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F04AtanUp - q11EdgeS000G003082F04AtanDown)) = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G003082F04AtanSeries.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec0411bbb7fcb2c4
  have hBridge52 : q11EdgeS000G003082F04AtanSeries.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_732625e201d485c7
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) - ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat))) = q11EdgeS000G003082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanH0) + ((q11EdgeS000G003082F04AtanDown * q11EdgeS000G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G003082F04AtanUp - q11EdgeS000G003082F04AtanDown)) = q11EdgeS000G003082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a07f27e3d433343c : q11EdgeS000G003082F04AtanShifted.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c43599484602a362 : q11EdgeS000G003082F04AtanShifted.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanShifted_exact : atanS q11EdgeS000G003082F04AtanReduced = q11EdgeS000G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G003082F04AtanReduced q11EdgeS000G003082F04AtanRatio q11EdgeS000G003082F04AtanIndex q11EdgeS000G003082F04AtanSeries q11EdgeS000G003082F04AtanShifted
    q11EdgeS000G003082F04AtanIndex_exact q11EdgeS000G003082F04AtanRatio_exact q11EdgeS000G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04AtanSeries.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec0411bbb7fcb2c4
  have hBridge5 : q11EdgeS000G003082F04AtanSeries.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_732625e201d485c7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G003082F04AtanSeries.lo) = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G003082F04AtanSeries.hi) = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G003082F04AtanShifted.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a07f27e3d433343c
  have hBridge17 : q11EdgeS000G003082F04AtanShifted.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43599484602a362
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G003082F04AtanSeries.lo) = q11EdgeS000G003082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G003082F04AtanSeries.hi) = q11EdgeS000G003082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G003082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f8897640e4d796e0 : q11EdgeS000G003082F04AtanPositive.lo = N3.frac (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce45ca0f14206162 : q11EdgeS000G003082F04AtanPositive.hi = N3.frac (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G003082F04AtanPositive_exact : atanP q11EdgeS000G003082F04AtanMagnitude = q11EdgeS000G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G003082F04AtanMagnitude q11EdgeS000G003082F04AtanReduced q11EdgeS000G003082F04AtanShifted q11EdgeS000G003082F04AtanPositive
    q11EdgeS000G003082F04AtanReduced_exact q11EdgeS000G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04AtanMagnitude = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (1 : Int) * 30737215850000000000 < (34532156731891112818021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34501419516041112818020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G003082F04AtanShifted.lo = N3.frac (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a07f27e3d433343c
  have hBridge24 : q11EdgeS000G003082F04AtanShifted.hi = N3.frac (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43599484602a362
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (15291234063474898278348355910791364139464616211384213692203361621442258618897845801416024811706747077365424360087000530426780748879335805236908948048058655217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F04AtanShifted.hi) = N3.frac (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (15291234047850546784016814792726470003767957952726915878695878097779161044599668031527517617796308447285434572217602429269463127437792082559569891937335762447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F04AtanShifted.lo) = N3.frac (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G003082F04AtanPositive.lo = N3.frac (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8897640e4d796e0
  have hBridge46 : q11EdgeS000G003082F04AtanPositive.hi = N3.frac (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce45ca0f14206162
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G003082F04AtanShifted.hi) = q11EdgeS000G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G003082F04AtanShifted.lo) = q11EdgeS000G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G003082F04AtanValue_exact : atanI q11EdgeS000G003082F04AtanArgument = q11EdgeS000G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G003082F04AtanArgument q11EdgeS000G003082F04AtanMagnitude q11EdgeS000G003082F04AtanPositive q11EdgeS000G003082F04AtanValue
    q11EdgeS000G003082F04AtanMagnitude_exact q11EdgeS000G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04AtanArgument = N3.frac (34532156731891112818021) (30737215850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30737215850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30737215849999999999 rfl
  have hInt7 : (0 : Int) * 30737215850000000000 ≤ (34532156731891112818021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532156731891112818021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G003082F04AtanPositive.lo = N3.frac (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8897640e4d796e0
  have hBridge10 : q11EdgeS000G003082F04AtanPositive.hi = N3.frac (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce45ca0f14206162
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1726130146579 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92692683466453646015154350812458062016597999924330326298641987408985950447164327215973933792262165450125809377989367798593869827365983940732474754434758648901416527748661248 rfl
  have hInt13 : (514405520155272306238658100374282748426812887990977775362666579681264414730270590440208586965875011170765871632331138310896903295642272937539122406705324191633935360231499923 : Int) * 1099511627776 < ((1726130146579 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234973716383950155173165937839984613120287868884580459128635478537437042572943595727841402449560840680677947703179395309428777552877143903905710857261778951098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G003082F04AtanPositive.lo) = N3.frac (1726130146579) 1099511627776 := root129_rdn_cert (1726130146579 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1726130146581 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92692685267818729350250182502000187961775961648774727905623065397451209765608397960258982765678157471418791166031646952646751865457715386721354098401140927319828135344603135 rfl
  have hInt17 : (514405520155570317094909384436486139467508225134058739078116700468249930448908941915026771175244167244951500853134319925206419014440480181627616286614022796188585333700138861 : Int) * 1099511627776 ≤ (1726130146581 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234973714582585071838070106150442487175109907160136057521654400548971783254499524983556353476144848659384965915137116155375895514785412457916831513295396672680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G003082F04AtanPositive.hi) = N3.frac (1726130146581) 1099511627776 := root129_rup_cert (1726130146581 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G003082F04AtanValue.lo = N3.frac (1726130146579) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G003082F04AtanValue.hi = N3.frac (1726130146581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1726130146579 : Int) * 1099511627776 = (1726130146579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G003082F04AtanPositive.lo) = q11EdgeS000G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726130146581 : Int) * 1099511627776 = (1726130146581 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G003082F04AtanPositive.hi) = q11EdgeS000G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G003082F04 : EV := ⟨⟨((1772819677889 : Rat) / 274877906944), ((3545639355887 : Rat) / 549755813888)⟩, ⟨((4249494236009 : Rat) / 2199023255552), ((531186779509 : Rat) / 274877906944)⟩, ⟨((1726130146579 : Rat) / 1099511627776), ((1726130146581 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G003082F04AtU_exact : edge q11EdgeS000G003082F04U q11EdgeS000G003082Y = q11EdgeS000G003082F04 := by
  refine q11Edge082_exact q11EdgeS000G003082F04U q11EdgeS000G003082Y q11EdgeS000G003082F04LogArgument q11EdgeS000G003082F04AtanArgument q11EdgeS000G003082F04LogValue q11EdgeS000G003082F04AtanValue q11EdgeS000G003082F04
    q11EdgeS000G003082F04LogArgument_exact q11EdgeS000G003082F04AtanArgument_exact q11EdgeS000G003082F04LogValue_exact q11EdgeS000G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G003082F04U = N3.frac (34532156731891112818021) (5000036031976438645000) := rfl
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
  have hInt18 : (0 : Int) * 5000036031976438645000 ≤ (34532156731891112818021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34532156731891112818021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000007206395287729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000007206395287728 rfl
  have hInt22 : (0 : Int) * 1000007206395287729 ≤ (6147443170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6147443170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G003082F04LogValue.lo = N3.frac (4249494236009) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G003082F04LogValue.hi = N3.frac (531186779509) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4249494236009 : Int) * (2199023255552 : Int) = (4249494236009 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) = N3.frac (4249494236009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (531186779509 : Int) * (274877906944 : Int) = (531186779509 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) = N3.frac (531186779509) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G003082F04AtanValue.lo = N3.frac (1726130146579) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G003082F04AtanValue.hi = N3.frac (1726130146581) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4249494236009 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2050470980457 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (2050470980457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34532156731891112818021 : Int) * (2050470980457 : Int) * (10995195512914132082086683607040000 : Int) = (70807185271335562979732320088415597 : Int) * 5000036031976438645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (70807185271335562979732320088415597) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6147443170000000 : Int) * (1726130146579 : Int) * (8589996494464165689130221568 : Int) = (82900679532173221995546875 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.lo) = N3.frac (82900679532173221995546875) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995195512914132082086683607040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70807185271335562979732320088415597 : Int) * 8589996494464165689130221568 + (82900679532173221995546875 : Int) * 10995195512914132082086683607040000) * (10995195512914132082086683607040000 : Int) = (70913298141136744703886620088415597 : Int) * 10995195512914132082086683607040000 * 8589996494464165689130221568 := rfl
  have hBridge57 : ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.lo)) = N3.frac (70913298141136744703886620088415597) (10995195512914132082086683607040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((531186779509 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256308872565 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (256308872565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000036031976438645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274879887822853302052167090176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34532156731891112818021 : Int) * (256308872565 : Int) * (274879887822853302052167090176000 : Int) = (1770179631837777221346036504898773 : Int) * 5000036031976438645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (1770179631837777221346036504898773) (274879887822853302052167090176000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000007206395287729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6147443170000000 : Int) * (1726130146581 : Int) * (8589996494464165689130221568 : Int) = (82900679532269275795078125 : Int) * 1000007206395287729 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.hi) = N3.frac (82900679532269275795078125) (8589996494464165689130221568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274879887822853302052167090176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8589996494464165689130221568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274879887822853302052167090176000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1770179631837777221346036504898773 : Int) * 8589996494464165689130221568 + (82900679532269275795078125 : Int) * 274879887822853302052167090176000) * (274879887822853302052167090176000 : Int) = (1772832453582809838171479004898773 : Int) * 274879887822853302052167090176000 * 8589996494464165689130221568 := rfl
  have hBridge77 : ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.hi)) = N3.frac (1772832453582809838171479004898773) (274879887822853302052167090176000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995195512914132082086683607040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7091278711556 : Int) * 10995195512914132082086683607040000 ≤ (70913298141136744703886620088415597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2018046452463410325096287302582272 rfl
  have hInt80 : (70913298141136744703886620088415597 : Int) * 1099511627776 < ((7091278711556 : Int)+1) * 10995195512914132082086683607040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8977149060450721756990396304457727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.lo))) = N3.frac (7091278711556) 1099511627776 := root129_rdn_cert (7091278711556 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274879887822853302052167090176000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7091278711774 : Int)-1) * 274879887822853302052167090176000 < (1772832453582809838171479004898773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205294974139319627447375493070847 rfl
  have hInt84 : (1772832453582809838171479004898773 : Int) * 1099511627776 ≤ (7091278711774 : Int) * 274879887822853302052167090176000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69584913683533674604791597105152 rfl
  have hBridge85 : (rup ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.hi))) = N3.frac (7091278711774) 1099511627776 := root129_rup_cert (7091278711774 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G003082F04.g.lo = N3.frac (1772819677889) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7091278711556 : Int) * 274877906944 = (1772819677889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.lo))) = q11EdgeS000G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G003082F04.g.hi = N3.frac (3545639355887) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7091278711774 : Int) * 549755813888 = (3545639355887 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G003082Y * q11EdgeS000G003082F04AtanValue.hi))) = q11EdgeS000G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G003082F04.l.lo = N3.frac (4249494236009) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4249494236009 : Int) * 2199023255552 = (4249494236009 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.lo) = q11EdgeS000G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G003082F04.l.hi = N3.frac (531186779509) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (531186779509 : Int) * 274877906944 = (531186779509 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G003082F04LogValue.hi) = q11EdgeS000G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G003082F04.a.lo = N3.frac (1726130146579) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1726130146579 : Int) * 1099511627776 = (1726130146579 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G003082F04AtanValue.lo = q11EdgeS000G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G003082F04.a.hi = N3.frac (1726130146581) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1726130146581 : Int) * 1099511627776 = (1726130146581 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G003082F04AtanValue.hi = q11EdgeS000G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G003082F04_exact : edge (q11EdgeS000G003082X + frequencyEdge 4) q11EdgeS000G003082Y = q11EdgeS000G003082F04 := by
  rw [q11EdgeS000G003082F04U_exact]
  exact q11EdgeS000G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
