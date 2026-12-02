/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082F04U : Rat := ((1446325058156312761709 : Rat) / 214953574453150205000)
def q11EdgeS004G003082F04LogArgument : Rat := ((2107539781808814490322352887717094616600681 : Rat) / 46205039170185988452510448291542025000000)
def q11EdgeS004G003082F04AtanArgument : Rat := ((1446325058156312761709 : Rat) / 125234212410000000000)
theorem q11EdgeS004G003082F04U_exact : q11EdgeS004G003082X + frequencyEdge 4 = q11EdgeS004G003082F04U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 2 + (9 : Int) * 214953574453150205000) * (214953574453150205000 : Int) = (1446325058156312761709 : Int) * 214953574453150205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G003082X + frequencyEdge 4) = N3.frac (1446325058156312761709) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082F04U = N3.frac (1446325058156312761709) (214953574453150205000) := rfl
  have hInt9 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1446325058156312761709 : Int) * 214953574453150205000 = (1446325058156312761709 : Int) * 214953574453150205000 := rfl
  have hBridge12 : (q11EdgeS004G003082X + frequencyEdge 4) = q11EdgeS004G003082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082F04LogArgument_exact : q11EdgeS004G003082F04U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082F04LogArgument := by
  have hBridge1 : q11EdgeS004G003082F04U = N3.frac (1446325058156312761709) (214953574453150205000) := rfl
  have hInt2 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1446325058156312761709 : Int) * (1446325058156312761709 : Int) * (46205039170185988452510448291542025000000 : Int) = (2091856173850861492314252887717094616600681 : Int) * 214953574453150205000 * 214953574453150205000 := rfl
  have hBridge6 : (q11EdgeS004G003082F04U * q11EdgeS004G003082F04U) = N3.frac (2091856173850861492314252887717094616600681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04U ^ 2) = (q11EdgeS004G003082F04U * q11EdgeS004G003082F04U) := pow_two q11EdgeS004G003082F04U
  have hBridge8 : (q11EdgeS004G003082F04U ^ 2) = N3.frac (2091856173850861492314252887717094616600681) (46205039170185988452510448291542025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2091856173850861492314252887717094616600681 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 46205039170185988452510448291542025000000) * (46205039170185988452510448291542025000000 : Int) = (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082F04U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082F04LogArgument = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := rfl
  have hInt23 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 = (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 := rfl
  have hBridge26 : ((q11EdgeS004G003082F04U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082F04AtanArgument_exact : q11EdgeS004G003082F04U / q11EdgeS004G003082Y = q11EdgeS004G003082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G003082F04U = N3.frac (1446325058156312761709) (214953574453150205000) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1446325058156312761709 : Int) * 42990714890630041 * (125234212410000000000 : Int) = (1446325058156312761709 : Int) * 214953574453150205000 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082F04U / q11EdgeS004G003082Y) = N3.frac (1446325058156312761709) (125234212410000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082F04AtanArgument = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hInt10 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1446325058156312761709 : Int) * 125234212410000000000 = (1446325058156312761709 : Int) * 125234212410000000000 := rfl
  have hBridge13 : (q11EdgeS004G003082F04U / q11EdgeS004G003082Y) = q11EdgeS004G003082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082F04LogK : Int := 6
def q11EdgeS004G003082F04LogDown : Rat := ((391810702921 : Rat) / 549755813888)
def q11EdgeS004G003082F04LogUp : Rat := ((783621405843 : Rat) / 1099511627776)
def q11EdgeS004G003082F04LogY : Rat := ((-157945110967 : Rat) / 941566516809)
theorem q11EdgeS004G003082F04LogK_exact : logRed q11EdgeS004G003082F04LogArgument = q11EdgeS004G003082F04LogK := by
  have hBridge1 : q11EdgeS004G003082F04LogArgument = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := rfl
  have hInt2 : (46205039170185988452510448291542025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8085616143846454342431616999521688610279 : Int) * 2107539781808814490322352887717094616600681 + (368807342004973577343862486098723779122239 : Int) * 46205039170185988452510448291542025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082F04LogArgument.num = (2107539781808814490322352887717094616600681 : Int) ∧ q11EdgeS004G003082F04LogArgument.den = (46205039170185988452510448291542025000000 : Nat) := N3.canonical hInt2 (-8085616143846454342431616999521688610279) (368807342004973577343862486098723779122239) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2107539781808814490322352887717094616600681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2107539781808814490322352887717094616600681 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2107539781808814490322352887717094616600681 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 46205039170185988452510448291542025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (46205039170185988452510448291542025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 46205039170185988452510448291542025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1478561253445951630480334345329344800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2107539781808814490322352887717094616600681 : Int) * 1 * (1478561253445951630480334345329344800000000 : Int) = (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082F04LogArgument / pow2z (5 : Int)) = N3.frac (2107539781808814490322352887717094616600681) (1478561253445951630480334345329344800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1478561253445951630480334345329344800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1478561253445951630480334345329344799999999 rfl
  have hInt41 : (4 : Int) * 1478561253445951630480334345329344800000000 < (2107539781808814490322352887717094616600681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408374331642636949045721281833904649802042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G003082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2107539781808814490322352887717094616600681 : Int) - (Nat.log2 46205039170185988452510448291542025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G003082F04LogDown_exact : rdn (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK) = q11EdgeS004G003082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogArgument = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2957122506891903260960668690658689600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2107539781808814490322352887717094616600681 : Int) * 1 * (2957122506891903260960668690658689600000000 : Int) = (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK) = N3.frac (2107539781808814490322352887717094616600681) (2957122506891903260960668690658689600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2957122506891903260960668690658689600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (783621405842 : Int) * 2957122506891903260960668690658689600000000 ≤ (2107539781808814490322352887717094616600681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1632926598082627689761101134516754900115456 rfl
  have hInt18 : (2107539781808814490322352887717094616600681 : Int) * 1099511627776 < ((783621405842 : Int)+1) * 2957122506891903260960668690658689600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324195908809275571199567556141934699884543 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK)) = N3.frac (783621405842) 1099511627776 := root129_rdn_cert (783621405842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F04LogDown = N3.frac (391810702921) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783621405842 : Int) * 549755813888 = (391810702921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK)) = q11EdgeS004G003082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F04LogUp_exact : rup (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK) = q11EdgeS004G003082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G003082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G003082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogArgument = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := rfl
  have hInt10 : (46205039170185988452510448291542025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2957122506891903260960668690658689600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2107539781808814490322352887717094616600681 : Int) * 1 * (2957122506891903260960668690658689600000000 : Int) = (2107539781808814490322352887717094616600681 : Int) * 46205039170185988452510448291542025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK) = N3.frac (2107539781808814490322352887717094616600681) (2957122506891903260960668690658689600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2957122506891903260960668690658689600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((783621405843 : Int)-1) * 2957122506891903260960668690658689600000000 < (2107539781808814490322352887717094616600681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1632926598082627689761101134516754900115455 rfl
  have hInt18 : (2107539781808814490322352887717094616600681 : Int) * 1099511627776 ≤ (783621405843 : Int) * 2957122506891903260960668690658689600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324195908809275571199567556141934699884544 rfl
  have hBridge19 : (rup (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK)) = N3.frac (783621405843) 1099511627776 := root129_rup_cert (783621405843 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082F04LogUp = N3.frac (783621405843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783621405843 : Int) * 1099511627776 = (783621405843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082F04LogArgument / pow2z q11EdgeS004G003082F04LogK)) = q11EdgeS004G003082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082F04LogY_exact : logCoordinate q11EdgeS004G003082F04LogDown = q11EdgeS004G003082F04LogY := by
  have hBridge1 : q11EdgeS004G003082F04LogDown = N3.frac (391810702921) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((391810702921 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-157945110967 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082F04LogDown - (1 : Rat)) = N3.frac (-157945110967) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((391810702921 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (941566516809 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082F04LogDown + (1 : Rat)) = N3.frac (941566516809) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-157945110967 : Int) * 549755813888 * (941566516809 : Int) = (-157945110967 : Int) * 549755813888 * (941566516809 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082F04LogDown - (1 : Rat)) / (q11EdgeS004G003082F04LogDown + (1 : Rat))) = N3.frac (-157945110967) (941566516809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082F04LogDown = ((q11EdgeS004G003082F04LogDown - (1 : Rat)) / (q11EdgeS004G003082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082F04LogDown = N3.frac (-157945110967) (941566516809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt23 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-157945110967 : Int) * 941566516809 = (-157945110967 : Int) * 941566516809 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082F04LogDown = q11EdgeS004G003082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082F04LogH0 : Rat := ((10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372 : Rat) / 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685)
def q11EdgeS004G003082F04LogH1 : Rat := ((3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783 : Rat) / 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885)
def q11EdgeS004G003082F04LogH2 : Rat := ((2607423004958556705701296677421977536175265837100562767929869572903021792 : Rat) / 12774604736547173344321593725509356635959271331681156973814254259743295085)
def q11EdgeS004G003082F04LogH3 : Rat := ((2946401897915060589390657324510602174952743423965 : Rat) / 20173139644163440053152049664904549456237013307599)
def q11EdgeS004G003082F04LogH4 : Rat := ((369501573482946784001596 : Rat) / 3250674187111387224989097)
def q11EdgeS004G003082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F04LogP1 : Rat := ((24946658078377943675089 : Rat) / 886547505575832879542481)
def q11EdgeS004G003082F04LogP2 : Rat := ((622335749279499517354518859859423779599157921 : Rat) / 785966479642731430642287649281995433359883635361)
def q11EdgeS004G003082F04LogP3 : Rat := ((15525197147226817174631169636551012768559257337083920325952424729969 : Rat) / 696796621993482182417541475936873998325051163546244925844413868713270641)
def q11EdgeS004G003082F04LogP4 : Rat := ((387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241 : Rat) / 617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321)
def q11EdgeS004G003082F04LogP5 : Rat := ((9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449 : Rat) / 547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401)
def q11EdgeS004G003082F04LogP6 : Rat := ((241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961 : Rat) / 485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881)
theorem q11EdgeS004G003082F04LogH6_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 6 0 = q11EdgeS004G003082F04LogH6 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082F04LogH5_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 5 1 = q11EdgeS004G003082F04LogH5 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 886547505575832879542481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH6)) = q11EdgeS004G003082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 5 0 q11EdgeS004G003082F04LogH6 q11EdgeS004G003082F04LogH5 q11EdgeS004G003082F04LogH6_exact hBridge32
theorem q11EdgeS004G003082F04LogH4_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 4 2 = q11EdgeS004G003082F04LogH4 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH4 = N3.frac (369501573482946784001596) (3250674187111387224989097) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9752022561334161674967291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (1 : Int) * (9752022561334161674967291 : Int) = (24946658078377943675089 : Int) * 886547505575832879542481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH5) = N3.frac (24946658078377943675089) (9752022561334161674967291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9752022561334161674967291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3250674187111387224989097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9752022561334161674967291 + (24946658078377943675089 : Int) * 9) * (3250674187111387224989097 : Int) = (369501573482946784001596 : Int) * 9 * 9752022561334161674967291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH5)) = N3.frac (369501573482946784001596) (3250674187111387224989097) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3250674187111387224989097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3250674187111387224989097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369501573482946784001596 : Int) * 3250674187111387224989097 = (369501573482946784001596 : Int) * 3250674187111387224989097 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH5)) = q11EdgeS004G003082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 4 1 q11EdgeS004G003082F04LogH5 q11EdgeS004G003082F04LogH4 q11EdgeS004G003082F04LogH5_exact hBridge32
theorem q11EdgeS004G003082F04LogH3_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 3 3 = q11EdgeS004G003082F04LogH3 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH3 = N3.frac (2946401897915060589390657324510602174952743423965) (20173139644163440053152049664904549456237013307599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH4 = N3.frac (369501573482946784001596) (3250674187111387224989097) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3250674187111387224989097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2881877092023348579021721380700649922319573329657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (369501573482946784001596 : Int) * (2881877092023348579021721380700649922319573329657 : Int) = (9217829413101715766990849115707464661881442044 : Int) * 886547505575832879542481 * 3250674187111387224989097 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH4) = N3.frac (9217829413101715766990849115707464661881442044) (2881877092023348579021721380700649922319573329657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2881877092023348579021721380700649922319573329657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20173139644163440053152049664904549456237013307599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2881877092023348579021721380700649922319573329657 + (9217829413101715766990849115707464661881442044 : Int) * 7) * (20173139644163440053152049664904549456237013307599 : Int) = (2946401897915060589390657324510602174952743423965 : Int) * 7 * 2881877092023348579021721380700649922319573329657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH4)) = N3.frac (2946401897915060589390657324510602174952743423965) (20173139644163440053152049664904549456237013307599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20173139644163440053152049664904549456237013307599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20173139644163440053152049664904549456237013307599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2946401897915060589390657324510602174952743423965 : Int) * 20173139644163440053152049664904549456237013307599 = (2946401897915060589390657324510602174952743423965 : Int) * 20173139644163440053152049664904549456237013307599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH4)) = q11EdgeS004G003082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 3 2 q11EdgeS004G003082F04LogH4 q11EdgeS004G003082F04LogH3 q11EdgeS004G003082F04LogH4_exact hBridge32
theorem q11EdgeS004G003082F04LogH2_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 2 4 = q11EdgeS004G003082F04LogH2 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH2 = N3.frac (2607423004958556705701296677421977536175265837100562767929869572903021792) (12774604736547173344321593725509356635959271331681156973814254259743295085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH3 = N3.frac (2946401897915060589390657324510602174952743423965) (20173139644163440053152049664904549456237013307599) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20173139644163440053152049664904549456237013307599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2554920947309434668864318745101871327191854266336231394762850851948659017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (2946401897915060589390657324510602174952743423965 : Int) * (2554920947309434668864318745101871327191854266336231394762850851948659017 : Int) = (10500411529824407367395586464021241796682314152866274633403744190872555 : Int) * 886547505575832879542481 * 20173139644163440053152049664904549456237013307599 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH3) = N3.frac (10500411529824407367395586464021241796682314152866274633403744190872555) (2554920947309434668864318745101871327191854266336231394762850851948659017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2554920947309434668864318745101871327191854266336231394762850851948659017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12774604736547173344321593725509356635959271331681156973814254259743295085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2554920947309434668864318745101871327191854266336231394762850851948659017 + (10500411529824407367395586464021241796682314152866274633403744190872555 : Int) * 5) * (12774604736547173344321593725509356635959271331681156973814254259743295085 : Int) = (2607423004958556705701296677421977536175265837100562767929869572903021792 : Int) * 5 * 2554920947309434668864318745101871327191854266336231394762850851948659017 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH3)) = N3.frac (2607423004958556705701296677421977536175265837100562767929869572903021792) (12774604736547173344321593725509356635959271331681156973814254259743295085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12774604736547173344321593725509356635959271331681156973814254259743295085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12774604736547173344321593725509356635959271331681156973814254259743295085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2607423004958556705701296677421977536175265837100562767929869572903021792 : Int) * 12774604736547173344321593725509356635959271331681156973814254259743295085 = (2607423004958556705701296677421977536175265837100562767929869572903021792 : Int) * 12774604736547173344321593725509356635959271331681156973814254259743295085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH3)) = q11EdgeS004G003082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 2 3 q11EdgeS004G003082F04LogH3 q11EdgeS004G003082F04LogH2 q11EdgeS004G003082F04LogH3_exact hBridge32
theorem q11EdgeS004G003082F04LogH1_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 1 5 = q11EdgeS004G003082F04LogH1 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH1 = N3.frac (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783) (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH2 = N3.frac (2607423004958556705701296677421977536175265837100562767929869572903021792) (12774604736547173344321593725509356635959271331681156973814254259743295085) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12774604736547173344321593725509356635959271331681156973814254259743295085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (2607423004958556705701296677421977536175265837100562767929869572903021792 : Int) * (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) = (65046490170397871730509962204373489182898799838982267688219056814929115633006242642661934539488 : Int) * 886547505575832879542481 * 12774604736547173344321593725509356635959271331681156973814254259743295085 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH2) = N3.frac (65046490170397871730509962204373489182898799838982267688219056814929115633006242642661934539488) (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 + (65046490170397871730509962204373489182898799838982267688219056814929115633006242642661934539488 : Int) * 3) * (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) = (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783 : Int) * 3 * 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH2)) = N3.frac (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783) (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783 : Int) * 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 = (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783 : Int) * 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH2)) = q11EdgeS004G003082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 1 4 q11EdgeS004G003082F04LogH2 q11EdgeS004G003082F04LogH1 q11EdgeS004G003082F04LogH2_exact hBridge32
theorem q11EdgeS004G003082F04LogH0_exact : hsum (q11EdgeS004G003082F04LogY ^ 2) 0 6 = q11EdgeS004G003082F04LogH0 := by
  have hBridge1 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt2 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge6 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge8 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082F04LogH0 = N3.frac (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372) (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082F04LogH1 = N3.frac (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783) (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885) := rfl
  have hInt19 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24946658078377943675089 : Int) * (3840144478138103296288440139948901402380964246389042469536326873139980967640752509249962659874783 : Int) * (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) = (95798771267682367312892687411158869796812083431294356255479263712862247135385951474929011099395051150056171203576380687 : Int) * 886547505575832879542481 * 11325293963903116273673790533233583739594196339650180605544323448975155556023238799821902176005885 := rfl
  have hBridge23 : ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH1) = N3.frac (95798771267682367312892687411158869796812083431294356255479263712862247135385951474929011099395051150056171203576380687) (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 + (95798771267682367312892687411158869796812083431294356255479263712862247135385951474929011099395051150056171203576380687 : Int) * 1) * (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) = (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372 : Int) * 1 * 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH1)) = N3.frac (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372) (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372 : Int) * 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 = (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372 : Int) * 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082F04LogY ^ 2) * q11EdgeS004G003082F04LogH1)) = q11EdgeS004G003082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 0 5 q11EdgeS004G003082F04LogH1 q11EdgeS004G003082F04LogH0 q11EdgeS004G003082F04LogH1_exact hBridge32
theorem q11EdgeS004G003082F04LogP0_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F04LogP0 := by
  have hBridge1 : q11EdgeS004G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082F04LogP1_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F04LogP1 := by
  have hBridge1 : q11EdgeS004G003082F04LogP1 = N3.frac (24946658078377943675089) (886547505575832879542481) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24946658078377943675089 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 1 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP0 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24946658078377943675089 : Int) * 886547505575832879542481 = (24946658078377943675089 : Int) * 886547505575832879542481 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP0 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 0 q11EdgeS004G003082F04LogP0 q11EdgeS004G003082F04LogP1 q11EdgeS004G003082F04LogP0_exact hBridge19
theorem q11EdgeS004G003082F04LogP2_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F04LogP2 := by
  have hBridge1 : q11EdgeS004G003082F04LogP2 = N3.frac (622335749279499517354518859859423779599157921) (785966479642731430642287649281995433359883635361) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP1 = N3.frac (24946658078377943675089) (886547505575832879542481) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (785966479642731430642287649281995433359883635361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24946658078377943675089 : Int) * (24946658078377943675089 : Int) * (785966479642731430642287649281995433359883635361 : Int) = (622335749279499517354518859859423779599157921 : Int) * 886547505575832879542481 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP1 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (622335749279499517354518859859423779599157921) (785966479642731430642287649281995433359883635361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (785966479642731430642287649281995433359883635361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (785966479642731430642287649281995433359883635361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (622335749279499517354518859859423779599157921 : Int) * 785966479642731430642287649281995433359883635361 = (622335749279499517354518859859423779599157921 : Int) * 785966479642731430642287649281995433359883635361 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP1 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 1 q11EdgeS004G003082F04LogP1 q11EdgeS004G003082F04LogP2 q11EdgeS004G003082F04LogP1_exact hBridge19
theorem q11EdgeS004G003082F04LogP3_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F04LogP3 := by
  have hBridge1 : q11EdgeS004G003082F04LogP3 = N3.frac (15525197147226817174631169636551012768559257337083920325952424729969) (696796621993482182417541475936873998325051163546244925844413868713270641) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP2 = N3.frac (622335749279499517354518859859423779599157921) (785966479642731430642287649281995433359883635361) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (785966479642731430642287649281995433359883635361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (696796621993482182417541475936873998325051163546244925844413868713270641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (622335749279499517354518859859423779599157921 : Int) * (24946658078377943675089 : Int) * (696796621993482182417541475936873998325051163546244925844413868713270641 : Int) = (15525197147226817174631169636551012768559257337083920325952424729969 : Int) * 785966479642731430642287649281995433359883635361 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP2 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (15525197147226817174631169636551012768559257337083920325952424729969) (696796621993482182417541475936873998325051163546244925844413868713270641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (696796621993482182417541475936873998325051163546244925844413868713270641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (696796621993482182417541475936873998325051163546244925844413868713270641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15525197147226817174631169636551012768559257337083920325952424729969 : Int) * 696796621993482182417541475936873998325051163546244925844413868713270641 = (15525197147226817174631169636551012768559257337083920325952424729969 : Int) * 696796621993482182417541475936873998325051163546244925844413868713270641 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP2 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 2 q11EdgeS004G003082F04LogP2 q11EdgeS004G003082F04LogP3 q11EdgeS004G003082F04LogP2_exact hBridge19
theorem q11EdgeS004G003082F04LogP4_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F04LogP4 := by
  have hBridge1 : q11EdgeS004G003082F04LogP4 = N3.frac (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241) (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP3 = N3.frac (15525197147226817174631169636551012768559257337083920325952424729969) (696796621993482182417541475936873998325051163546244925844413868713270641) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (696796621993482182417541475936873998325051163546244925844413868713270641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15525197147226817174631169636551012768559257337083920325952424729969 : Int) * (24946658078377943675089 : Int) * (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 : Int) = (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241 : Int) * 696796621993482182417541475936873998325051163546244925844413868713270641 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP3 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241) (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241 : Int) * 617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 = (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241 : Int) * 617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP3 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 3 q11EdgeS004G003082F04LogP3 q11EdgeS004G003082F04LogP4 q11EdgeS004G003082F04LogP3_exact hBridge19
theorem q11EdgeS004G003082F04LogP5_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F04LogP5 := by
  have hBridge1 : q11EdgeS004G003082F04LogP5 = N3.frac (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449) (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP4 = N3.frac (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241) (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (387301784831276084034045966571890054492388619658219600272979433967966248726197132297042241 : Int) * (24946658078377943675089 : Int) * (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 : Int) = (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449 : Int) * 617743307121988160382206756358195476705137982162737123938781279035008484873994843626649209600321 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP4 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449) (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449 : Int) * 547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 = (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449 : Int) * 547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP4 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 4 q11EdgeS004G003082F04LogP4 q11EdgeS004G003082F04LogP5 q11EdgeS004G003082F04LogP4_exact hBridge19
theorem q11EdgeS004G003082F04LogP6_exact : (q11EdgeS004G003082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F04LogP6 := by
  have hBridge1 : q11EdgeS004G003082F04LogP6 = N3.frac (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961) (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881) := rfl
  have hBridge2 : q11EdgeS004G003082F04LogP5 = N3.frac (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449) (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401) := rfl
  have hBridge3 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hInt4 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge8 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge10 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge9.trans hBridge8
  have hInt11 : (547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9661885199331349648743801235993378724834544118027695419539480748358615206914311066581135526041309678968212434449 : Int) * (24946658078377943675089 : Int) * (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 : Int) = (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961 : Int) * 547658788015164241584534899831144202294516858758956379958301837968667621308335652666681849201004442001760570627350736401 * 886547505575832879542481 := rfl
  have hBridge15 : (q11EdgeS004G003082F04LogP5 * (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961) (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961 : Int) * 485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 = (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961 : Int) * 485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 := rfl
  have hBridge19 : (q11EdgeS004G003082F04LogP5 * (q11EdgeS004G003082F04LogY ^ 2)) = q11EdgeS004G003082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04LogY ^ 2) 5 q11EdgeS004G003082F04LogP5 q11EdgeS004G003082F04LogP6 q11EdgeS004G003082F04LogP5_exact hBridge19
def q11EdgeS004G003082F04LogPositive : QI := ⟨((2100170398633 : Rat) / 549755813888), ((4200340797645 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082F04LogPositive_exact : logPos q11EdgeS004G003082F04LogArgument q11EdgeS004G003082F04LogK = q11EdgeS004G003082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082F04LogArgument q11EdgeS004G003082F04LogK q11EdgeS004G003082F04LogDown q11EdgeS004G003082F04LogUp q11EdgeS004G003082F04LogY q11EdgeS004G003082F04LogH0 q11EdgeS004G003082F04LogP6 q11EdgeS004G003082F04LogPositive
    q11EdgeS004G003082F04LogDown_exact q11EdgeS004G003082F04LogUp_exact q11EdgeS004G003082F04LogY_exact q11EdgeS004G003082F04LogH0_exact q11EdgeS004G003082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04LogDown = N3.frac (391810702921) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082F04LogUp = N3.frac (783621405843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F04LogY = N3.frac (-157945110967) (941566516809) := rfl
  have hBridge7 : q11EdgeS004G003082F04LogH0 = N3.frac (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372) (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685) := rfl
  have hBridge8 : q11EdgeS004G003082F04LogP6 = N3.frac (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961) (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (391810702921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391810702920 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (941566516809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 941566516808 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-157945110967 : Int) * 1 < (0 : Int) * 941566516809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157945110966 rfl
  have hBridge16 : q11EdgeS004G003082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082F04LogY) = N3.frac (157945110967) (941566516809) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-157945110967) (941566516809))
  have hInt18 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-157945110967 : Int) * (10136209884879026796362699184315469245196287827345494655491012959805101971121539583697429579784476487848999966038339881372 : Int) * (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) = (-1600964795052020182722473034646347175867203412586555490409033477807651941521541998990973499131727318817312726775904823939762156206724 : Int) * 941566516809 * 10040411113611344429049806496904310375399475743914200299235533696092239723986153632222500568685081436698943794834763500685 := rfl
  have hBridge22 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0) = N3.frac (-1600964795052020182722473034646347175867203412586555490409033477807651941521541998990973499131727318817312726775904823939762156206724) (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1600964795052020182722473034646347175867203412586555490409033477807651941521541998990973499131727318817312726775904823939762156206724 : Int) * (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) = (-3201929590104040365444946069292694351734406825173110980818066955615303883043083997981946998263454637634625453551809647879524312413448 : Int) * 1 * 9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) = N3.frac (-3201929590104040365444946069292694351734406825173110980818066955615303883043083997981946998263454637634625453551809647879524312413448) (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457154584383973033215930484981896294682587191508314550386575021647427485065694948268169333638723741233956317633307999350494901032587589120196982795754258729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157945110967 : Int) * (241031746460259702314000317268017287211746097376377185443005481836111816346427958658747077301143435195842775276767184306106522566740961 : Int) * (457154584383973033215930484981896294682587191508314550386575021647427485065694948268169333638723741233956317633307999350494901032587589120196982795754258729 : Int) = (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 941566516809 * 485525532421527697451503869901454380024183653179899161754002517851260811109838736109334835486303401347310513263126483270806516304053783312550881 := rfl
  have hBridge32 : ((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) = N3.frac (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287) (457154584383973033215930484981896294682587191508314550386575021647427485065694948268169333638723741233956317633307999350494901032587589120196982795754258729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (941566516809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-157945110967 : Int) * (-157945110967 : Int) * (886547505575832879542481 : Int) = (24946658078377943675089 : Int) * 941566516809 * 941566516809 := rfl
  have hBridge37 : (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) = N3.frac (24946658078377943675089) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082F04LogY ^ 2) = (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogY) := pow_two q11EdgeS004G003082F04LogY
  have hBridge39 : (q11EdgeS004G003082F04LogY ^ 2) = N3.frac (24946658078377943675089) (886547505575832879542481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 886547505575832879542481 - (24946658078377943675089 : Int) * 1) * (886547505575832879542481 : Int) = (861600847497454935867392 : Int) * 1 * 886547505575832879542481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2)) = N3.frac (861600847497454935867392) (886547505575832879542481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (457154584383973033215930484981896294682587191508314550386575021647427485065694948268169333638723741233956317633307999350494901032587589120196982795754258729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (886547505575832879542481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (444290661092933505429291079201021304254835641015032890973454024504802517069778495796142457092709501346843356034932725372711993665199003214493273254766051328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (861600847497454935867392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 886547505575832879542481 * (444290661092933505429291079201021304254835641015032890973454024504802517069778495796142457092709501346843356034932725372711993665199003214493273254766051328 : Int) = (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 457154584383973033215930484981896294682587191508314550386575021647427485065694948268169333638723741233956317633307999350494901032587589120196982795754258729 * (861600847497454935867392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))) = N3.frac (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287) (444290661092933505429291079201021304254835641015032890973454024504802517069778495796142457092709501346843356034932725372711993665199003214493273254766051328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (444290661092933505429291079201021304254835641015032890973454024504802517069778495796142457092709501346843356034932725372711993665199003214493273254766051328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * (222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 : Int) = (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 1 * 444290661092933505429291079201021304254835641015032890973454024504802517069778495796142457092709501346843356034932725372711993665199003214493273254766051328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2)))) = N3.frac (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287) (222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G003082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G003082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((783621405843 : Int) * 549755813888 - (391810702921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (783621405842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (391810702921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (783621405842 : Int) = (1 : Int) * 1099511627776 * (391810702921 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) / q11EdgeS004G003082F04LogDown) = N3.frac (1) (783621405842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3201929590104040365444946069292694351734406825173110980818066955615303883043083997981946998263454637634625453551809647879524312413448 : Int) * 222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 - (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165) * (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) = (-376197988616824340054359261518282445489533656079745268650274156069674560671694517030042411660643160134519262512552160062085357646444178887157929246919572019 : Int) * 9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 * 222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) = N3.frac (-376197988616824340054359261518282445489533656079745268650274156069674560671694517030042411660643160134519262512552160062085357646444178887157929246919572019) (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-376197988616824340054359261518282445489533656079745268650274156069674560671694517030042411660643160134519262512552160062085357646444178887157929246919572019 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) * (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Int) = (404661588446463717807250001815705180010365690538113894036466068685158534818083866224555085529704380942235838827705532038996471435141437386150196021368911859479278069692989 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogK : Rat) * L2.lo)) = N3.frac (404661588446463717807250001815705180010365690538113894036466068685158534818083866224555085529704380942235838827705532038996471435141437386150196021368911859479278069692989) (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3201929590104040365444946069292694351734406825173110980818066955615303883043083997981946998263454637634625453551809647879524312413448 : Int) * 222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 + (38069785941235528137623166788570196708733547375941082119242637882593983740656488444427095609516026747990960518174237062252135602526390748689219287 : Int) * 9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165) * (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) = (-376197988236126480642003980142050777603831688992409794890863334877248181845754679623477527216372204039358995032642554880342987023922822861894021760027379149 : Int) * 9453714919573406343048013136865649761543123578121977655503946967711719731689066244437283485732833789595129932071832595045262735514165 * 222145330546466752714645539600510652127417820507516445486727012252401258534889247898071228546354750673421678017466362686355996832599501607246636627383025664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) = N3.frac (-376197988236126480642003980142050777603831688992409794890863334877248181845754679623477527216372204039358995032642554880342987023922822861894021760027379149) (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (783621405842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-376197988236126480642003980142050777603831688992409794890863334877248181845754679623477527216372204039358995032642554880342987023922822861894021760027379149 : Int) * 783621405842 + (1 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) * (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) = (-376197988234709052985674378378628167914908355022782405883908731992736802996291748858554562235055467766103312575517964516213734165094969535159098015919818189 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 * 783621405842 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) / q11EdgeS004G003082F04LogDown)) = N3.frac (-376197988234709052985674378378628167914908355022782405883908731992736802996291748858554562235055467766103312575517964516213734165094969535159098015919818189) (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-376197988234709052985674378378628167914908355022782405883908731992736802996291748858554562235055467766103312575517964516213734165094969535159098015919818189 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320) * (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Int) = (404661588482905071326246168336400702333598786398116238390159836108040924939544263805565893251951921397611327756827010888986770070802867767218379074955656060969432250107331 : Int) * 1110726652732333763573227698002553260637089102537582227433635061262006292674446239490356142731773753367108390087331813431779984162997508036233183136915128320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) / q11EdgeS004G003082F04LogDown)) + ((q11EdgeS004G003082F04LogK : Rat) * L2.hi)) = N3.frac (404661588482905071326246168336400702333598786398116238390159836108040924939544263805565893251951921397611327756827010888986770070802867767218379074955656060969432250107331) (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4200340797266 : Int) * 105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 ≤ (404661588446463717807250001815705180010365690538113894036466068685158534818083866224555085529704380942235838827705532038996471435141437386150196021368911859479278069692989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58176507435933534920423114008781163986255934107434330462953186425328334899850716103836354828463986054996756805090919458242939872532968187851948651020006149477507964862464 rfl
  have hInt115 : (404661588446463717807250001815705180010365690538113894036466068685158534818083866224555085529704380942235838827705532038996471435141437386150196021368911859479278069692989 : Int) * 1099511627776 < ((4200340797266 : Int)+1) * 105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47750640689937528652768309216865165954262359515305673831788926808429284259318122348536781952444002814394531006887593633014153954046841767385743527411993850522492035137535 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogK : Rat) * L2.lo))) = N3.frac (4200340797266) 1099511627776 := root129_rdn_cert (4200340797266 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4200340797645 : Int)-1) * 105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 < (404661588482905071326246168336400702333598786398116238390159836108040924939544263805565893251951921397611327756827010888986770070802867767218379074955656060969432250107331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85406441888812292927953276007034898577365196217629604409811696317332387351355807243734746947560315175314263874402745667512754134142727999903657400292753894061858520825855 rfl
  have hInt119 : (404661588482905071326246168336400702333598786398116238390159836108040924939544263805565893251951921397611327756827010888986770070802867767218379074955656060969432250107331 : Int) * 1099511627776 ≤ (4200340797645 : Int) * 105927148125871063573191423225646329940518293622740004294742113233757619159168838452373136780907988869391287811978513091257093826579809955237692178432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20520706237058770645238147218611431363153097405110399884930416916425231807813031208638389833347673694077023937575767423744339692437081955334034778139246105938141479174144 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) / q11EdgeS004G003082F04LogDown)) + ((q11EdgeS004G003082F04LogK : Rat) * L2.hi))) = N3.frac (4200340797645) 1099511627776 := root129_rup_cert (4200340797645 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082F04LogPositive.lo = N3.frac (2100170398633) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G003082F04LogPositive.hi = N3.frac (4200340797645) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4200340797266 : Int) * 549755813888 = (2100170398633 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogK : Rat) * L2.lo))) = q11EdgeS004G003082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4200340797645 : Int) * 1099511627776 = (4200340797645 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082F04LogY * q11EdgeS004G003082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082F04LogY) * q11EdgeS004G003082F04LogP6) / ((1 : Rat) - (q11EdgeS004G003082F04LogY ^ 2))))) + ((q11EdgeS004G003082F04LogUp - q11EdgeS004G003082F04LogDown) / q11EdgeS004G003082F04LogDown)) + ((q11EdgeS004G003082F04LogK : Rat) * L2.hi))) = q11EdgeS004G003082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082F04LogValue : QI := ⟨((2100170398633 : Rat) / 549755813888), ((4200340797645 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082F04LogValue_exact : logI q11EdgeS004G003082F04LogArgument = q11EdgeS004G003082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082F04LogArgument q11EdgeS004G003082F04LogK q11EdgeS004G003082F04LogPositive q11EdgeS004G003082F04LogValue q11EdgeS004G003082F04LogK_exact q11EdgeS004G003082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04LogArgument = N3.frac (2107539781808814490322352887717094616600681) (46205039170185988452510448291542025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (46205039170185988452510448291542025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46205039170185988452510448291542024999999 rfl
  have hInt7 : (0 : Int) * 46205039170185988452510448291542025000000 < (2107539781808814490322352887717094616600681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2107539781808814490322352887717094616600680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F04LogPositive.lo = N3.frac (2100170398633) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G003082F04LogPositive.hi = N3.frac (4200340797645) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082F04LogValue.lo = N3.frac (2100170398633) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G003082F04LogValue.hi = N3.frac (4200340797645) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2100170398633 : Int) * 549755813888 = (2100170398633 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G003082F04LogPositive.lo = q11EdgeS004G003082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4200340797645 : Int) * 1099511627776 = (4200340797645 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082F04LogPositive.hi = q11EdgeS004G003082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082F04AtanMagnitude : Rat := ((1446325058156312761709 : Rat) / 125234212410000000000)
def q11EdgeS004G003082F04AtanReduced : Rat := ((125234212410000000000 : Rat) / 1446325058156312761709)
def q11EdgeS004G003082F04AtanRatio : Rat := ((125234212410000000000 : Rat) / 1446325058156312761709)
def q11EdgeS004G003082F04AtanDown : Rat := ((23801093669 : Rat) / 274877906944)
def q11EdgeS004G003082F04AtanUp : Rat := ((95204374677 : Rat) / 1099511627776)
def q11EdgeS004G003082F04AtanIndex : Nat := 0
theorem q11EdgeS004G003082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082F04AtanArgument = q11EdgeS004G003082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082F04AtanArgument = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (0 : Int) * 125234212410000000000 ≤ (1446325058156312761709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1446325058156312761709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082F04AtanMagnitude = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446325058156312761709 : Int) * 125234212410000000000 = (1446325058156312761709 : Int) * 125234212410000000000 := rfl
  have hBridge11 : q11EdgeS004G003082F04AtanArgument = q11EdgeS004G003082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082F04AtanMagnitude = q11EdgeS004G003082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G003082F04AtanMagnitude = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt5 : (1 : Int) * 125234212410000000000 < (1446325058156312761709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321090845746312761708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (125234212410000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 125234212410000000000 * (1446325058156312761709 : Int) = (125234212410000000000 : Int) * 1 * (1446325058156312761709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082F04AtanMagnitude) = N3.frac (125234212410000000000) (1446325058156312761709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082F04AtanReduced = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hInt14 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125234212410000000000 : Int) * 1446325058156312761709 = (125234212410000000000 : Int) * 1446325058156312761709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082F04AtanMagnitude) = q11EdgeS004G003082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082F04AtanIndex_exact : atIdx q11EdgeS004G003082F04AtanReduced = q11EdgeS004G003082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G003082F04AtanReduced = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1446325058156312761709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1446325058156312761708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (125234212410000000000 : Int) * 8 < (1 : Int) * 1446325058156312761709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444451358876312761708 rfl
  have hBridge13 : q11EdgeS004G003082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G003082F04AtanIndex]
theorem q11EdgeS004G003082F04AtanRatio_exact : (q11EdgeS004G003082F04AtanReduced - (q11EdgeS004G003082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082F04AtanReduced * ((q11EdgeS004G003082F04AtanIndex : Rat) / 4)) = q11EdgeS004G003082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G003082F04AtanReduced = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G003082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G003082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G003082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((125234212410000000000 : Int) * 1 - (0 : Int) * 1446325058156312761709) * (1446325058156312761709 : Int) = (125234212410000000000 : Int) * 1446325058156312761709 * 1 := rfl
  have hBridge16 : (q11EdgeS004G003082F04AtanReduced - ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (125234212410000000000) (1446325058156312761709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125234212410000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1446325058156312761709 * 1 := rfl
  have hBridge22 : (q11EdgeS004G003082F04AtanReduced * ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082F04AtanReduced * ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (125234212410000000000 : Int) * 1 * (1446325058156312761709 : Int) = (125234212410000000000 : Int) * 1446325058156312761709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F04AtanReduced - ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F04AtanReduced * ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125234212410000000000) (1446325058156312761709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082F04AtanRatio = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hInt35 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1446325058156312761709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (125234212410000000000 : Int) * 1446325058156312761709 = (125234212410000000000 : Int) * 1446325058156312761709 := rfl
  have hBridge38 : ((q11EdgeS004G003082F04AtanReduced - ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082F04AtanReduced * ((q11EdgeS004G003082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082F04AtanDown_exact : rdn q11EdgeS004G003082F04AtanRatio = q11EdgeS004G003082F04AtanDown := by
  have hBridge1 : q11EdgeS004G003082F04AtanRatio = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hInt2 : 0 < (1446325058156312761709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95204374676 : Int) * 1446325058156312761709 ≤ (125234212410000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163349959776057918716 rfl
  have hInt4 : (125234212410000000000 : Int) * 1099511627776 < ((95204374676 : Int)+1) * 1446325058156312761709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282975098380254842992 rfl
  have hBridge5 : (rdn q11EdgeS004G003082F04AtanRatio) = N3.frac (95204374676) 1099511627776 := root129_rdn_cert (95204374676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95204374676 : Int) * 274877906944 = (23801093669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082F04AtanRatio) = q11EdgeS004G003082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082F04AtanUp_exact : rup q11EdgeS004G003082F04AtanRatio = q11EdgeS004G003082F04AtanUp := by
  have hBridge1 : q11EdgeS004G003082F04AtanRatio = N3.frac (125234212410000000000) (1446325058156312761709) := rfl
  have hInt2 : 0 < (1446325058156312761709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95204374677 : Int)-1) * 1446325058156312761709 < (125234212410000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163349959776057918715 rfl
  have hInt4 : (125234212410000000000 : Int) * 1099511627776 ≤ (95204374677 : Int) * 1446325058156312761709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1282975098380254842993 rfl
  have hBridge5 : (rup q11EdgeS004G003082F04AtanRatio) = N3.frac (95204374677) 1099511627776 := root129_rup_cert (95204374677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082F04AtanUp = N3.frac (95204374677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95204374677 : Int) * 1099511627776 = (95204374677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082F04AtanRatio) = q11EdgeS004G003082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082F04AtanH0 : Rat := ((8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G003082F04AtanH1 : Rat := ((37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G003082F04AtanH2 : Rat := ((297340288194183436564491285770921075764331525467550587317655954283740333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G003082F04AtanH3 : Rat := ((561914478247391814484786278631877980357693606735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G003082F04AtanH4 : Rat := ((826038072446492950676447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G003082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082F04AtanP1 : Rat := ((566492059840511881561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G003082F04AtanP2 : Rat := ((320913253862346094505370271243212491796721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G003082F04AtanP3 : Rat := ((181794810210601544468659157896444624554070550868740245240161481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G003082F04AtanP4 : Rat := ((102985316504518590542768386136968344941451845369082959554488653528752079718786351841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G003082F04AtanP5 : Rat := ((58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G003082F04AtanP6 : Rat := ((33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G003082F04AtanH6_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 6 0 = q11EdgeS004G003082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082F04AtanH5_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 5 1 = q11EdgeS004G003082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-566492059840511881561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH6)) = q11EdgeS004G003082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 5 0 q11EdgeS004G003082F04AtanH6 q11EdgeS004G003082F04AtanH5 q11EdgeS004G003082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8de758f0869e10af : q11EdgeS004G003082F04AtanH4 = N3.frac (826038072446492950676447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanH4_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 4 2 = q11EdgeS004G003082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH4 = N3.frac (826038072446492950676447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8de758f0869e10af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-566492059840511881561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-566492059840511881561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH5) = N3.frac (-566492059840511881561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-566492059840511881561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826038072446492950676447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH5)) = N3.frac (826038072446492950676447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826038072446492950676447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826038072446492950676447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH5)) = q11EdgeS004G003082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 4 1 q11EdgeS004G003082F04AtanH5 q11EdgeS004G003082F04AtanH4 q11EdgeS004G003082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_303940e6eb22658f : q11EdgeS004G003082F04AtanH3 = N3.frac (561914478247391814484786278631877980357693606735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanH3_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 3 3 = q11EdgeS004G003082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH3 = N3.frac (561914478247391814484786278631877980357693606735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_303940e6eb22658f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH4 = N3.frac (826038072446492950676447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8de758f0869e10af
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-566492059840511881561 : Int) * (826038072446492950676447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-467944009166899773470709324303156235696293767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH4) = N3.frac (-467944009166899773470709324303156235696293767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-467944009166899773470709324303156235696293767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561914478247391814484786278631877980357693606735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH4)) = N3.frac (561914478247391814484786278631877980357693606735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561914478247391814484786278631877980357693606735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561914478247391814484786278631877980357693606735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH4)) = q11EdgeS004G003082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 3 2 q11EdgeS004G003082F04AtanH4 q11EdgeS004G003082F04AtanH3 q11EdgeS004G003082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8d152e0817e75c99 : q11EdgeS004G003082F04AtanH2 = N3.frac (297340288194183436564491285770921075764331525467550587317655954283740333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanH2_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 2 4 = q11EdgeS004G003082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH2 = N3.frac (297340288194183436564491285770921075764331525467550587317655954283740333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d152e0817e75c99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH3 = N3.frac (561914478247391814484786278631877980357693606735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_303940e6eb22658f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-566492059840511881561 : Int) * (561914478247391814484786278631877980357693606735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-318320090236571495755315502790517828991426377915856070564175231913335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH3) = N3.frac (-318320090236571495755315502790517828991426377915856070564175231913335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-318320090236571495755315502790517828991426377915856070564175231913335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297340288194183436564491285770921075764331525467550587317655954283740333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH3)) = N3.frac (297340288194183436564491285770921075764331525467550587317655954283740333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297340288194183436564491285770921075764331525467550587317655954283740333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297340288194183436564491285770921075764331525467550587317655954283740333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH3)) = q11EdgeS004G003082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 2 3 q11EdgeS004G003082F04AtanH3 q11EdgeS004G003082F04AtanH2 q11EdgeS004G003082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_537fc6b2b3a61c91 : q11EdgeS004G003082F04AtanH1 = N3.frac (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanH1_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 1 5 = q11EdgeS004G003082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH1 = N3.frac (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_537fc6b2b3a61c91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH2 = N3.frac (297340288194183436564491285770921075764331525467550587317655954283740333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8d152e0817e75c99
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566492059840511881561 : Int) * (297340288194183436564491285770921075764331525467550587317655954283740333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-168440912332694411897097669966728138860336184431432196578358542992119561593597232358574699813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH2) = N3.frac (-168440912332694411897097669966728138860336184431432196578358542992119561593597232358574699813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-168440912332694411897097669966728138860336184431432196578358542992119561593597232358574699813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH2)) = N3.frac (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH2)) = q11EdgeS004G003082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 1 4 q11EdgeS004G003082F04AtanH2 q11EdgeS004G003082F04AtanH1 q11EdgeS004G003082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c1bb6754c1a0fce : q11EdgeS004G003082F04AtanH0 = N3.frac (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanH0_exact : hsum (-q11EdgeS004G003082F04AtanDown ^ 2) 0 6 = q11EdgeS004G003082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge8 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (-566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082F04AtanH0 = N3.frac (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7c1bb6754c1a0fce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082F04AtanH1 = N3.frac (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_537fc6b2b3a61c91
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-566492059840511881561 : Int) * (37475983930328608462343778651838580277370799730515069715177516961076846858032865097910608808667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-21229847331241775721068249766031717887643924486800003125053988127756788973913409792342871872585838174908720814289187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH1) = N3.frac (-21229847331241775721068249766031717887643924486800003125053988127756788973913409792342871872585838174908720814289187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-21229847331241775721068249766031717887643924486800003125053988127756788973913409792342871872585838174908720814289187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH1)) = N3.frac (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082F04AtanDown ^ 2)) * q11EdgeS004G003082F04AtanH1)) = q11EdgeS004G003082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082F04AtanDown ^ 2) 0 5 q11EdgeS004G003082F04AtanH1 q11EdgeS004G003082F04AtanH0 q11EdgeS004G003082F04AtanH1_exact hBridge33
theorem q11EdgeS004G003082F04AtanP0_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ddffe01000ce025e : q11EdgeS004G003082F04AtanP1 = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP1_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP1 = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ddffe01000ce025e
  have hBridge2 : q11EdgeS004G003082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP0 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (566492059840511881561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (566492059840511881561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP0 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 0 q11EdgeS004G003082F04AtanP0 q11EdgeS004G003082F04AtanP1 q11EdgeS004G003082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb655cf49271e4d4 : q11EdgeS004G003082F04AtanP2 = N3.frac (320913253862346094505370271243212491796721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP2_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP2 = N3.frac (320913253862346094505370271243212491796721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb655cf49271e4d4
  have hBridge2 : q11EdgeS004G003082F04AtanP1 = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ddffe01000ce025e
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (566492059840511881561 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (320913253862346094505370271243212491796721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP1 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (320913253862346094505370271243212491796721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320913253862346094505370271243212491796721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (320913253862346094505370271243212491796721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP1 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 1 q11EdgeS004G003082F04AtanP1 q11EdgeS004G003082F04AtanP2 q11EdgeS004G003082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0512d29b7477b06c : q11EdgeS004G003082F04AtanP3 = N3.frac (181794810210601544468659157896444624554070550868740245240161481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP3_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP3 = N3.frac (181794810210601544468659157896444624554070550868740245240161481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0512d29b7477b06c
  have hBridge2 : q11EdgeS004G003082F04AtanP2 = N3.frac (320913253862346094505370271243212491796721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cb655cf49271e4d4
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320913253862346094505370271243212491796721 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (181794810210601544468659157896444624554070550868740245240161481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP2 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (181794810210601544468659157896444624554070550868740245240161481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181794810210601544468659157896444624554070550868740245240161481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (181794810210601544468659157896444624554070550868740245240161481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP2 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 2 q11EdgeS004G003082F04AtanP2 q11EdgeS004G003082F04AtanP3 q11EdgeS004G003082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_33f4f35da44f95ef : q11EdgeS004G003082F04AtanP4 = N3.frac (102985316504518590542768386136968344941451845369082959554488653528752079718786351841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP4_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP4 = N3.frac (102985316504518590542768386136968344941451845369082959554488653528752079718786351841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33f4f35da44f95ef
  have hBridge2 : q11EdgeS004G003082F04AtanP3 = N3.frac (181794810210601544468659157896444624554070550868740245240161481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0512d29b7477b06c
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181794810210601544468659157896444624554070550868740245240161481 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (102985316504518590542768386136968344941451845369082959554488653528752079718786351841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP3 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (102985316504518590542768386136968344941451845369082959554488653528752079718786351841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102985316504518590542768386136968344941451845369082959554488653528752079718786351841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (102985316504518590542768386136968344941451845369082959554488653528752079718786351841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP3 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 3 q11EdgeS004G003082F04AtanP3 q11EdgeS004G003082F04AtanP4 q11EdgeS004G003082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fabd7e22650f2e22 : q11EdgeS004G003082F04AtanP5 = N3.frac (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP5_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP5 = N3.frac (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fabd7e22650f2e22
  have hBridge2 : q11EdgeS004G003082F04AtanP4 = N3.frac (102985316504518590542768386136968344941451845369082959554488653528752079718786351841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_33f4f35da44f95ef
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102985316504518590542768386136968344941451845369082959554488653528752079718786351841 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP4 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP4 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 4 q11EdgeS004G003082F04AtanP4 q11EdgeS004G003082F04AtanP5 q11EdgeS004G003082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9182a9f0d6486558 : q11EdgeS004G003082F04AtanP6 = N3.frac (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanP6_exact : (q11EdgeS004G003082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G003082F04AtanP6 = N3.frac (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9182a9f0d6486558
  have hBridge2 : q11EdgeS004G003082F04AtanP5 = N3.frac (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fabd7e22650f2e22
  have hBridge3 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23801093669 : Int) * (23801093669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (566492059840511881561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082F04AtanDown ^ 2) = (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanDown) := pow_two q11EdgeS004G003082F04AtanDown
  have hBridge10 : (q11EdgeS004G003082F04AtanDown ^ 2) = N3.frac (566492059840511881561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58340364079971801308718818718444250217515942199517187634079542861886101821104254172235514964245866303801 : Int) * (566492059840511881561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082F04AtanP5 * (q11EdgeS004G003082F04AtanDown ^ 2)) = N3.frac (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082F04AtanP5 * (q11EdgeS004G003082F04AtanDown ^ 2)) = q11EdgeS004G003082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082F04AtanDown ^ 2) 5 q11EdgeS004G003082F04AtanP5 q11EdgeS004G003082F04AtanP6 q11EdgeS004G003082F04AtanP5_exact hBridge19
def q11EdgeS004G003082F04AtanSeries : QI := ⟨((198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Rat) / (45045 * 2 ^ 494)), ((198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G003082F04AtanShifted : QI := ⟨((198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Rat) / (45045 * 2 ^ 494)), ((198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G003082F04AtanPositive : QI := ⟨((65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Rat) / (859165191650390625 * 2 ^ 494)), ((65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G003082F04AtanValue : QI := ⟨((816070658603 : Rat) / 549755813888), ((204017664651 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_2e92c4e4b674e83c : q11EdgeS004G003082F04AtanSeries.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fad29703fd5168f5 : q11EdgeS004G003082F04AtanSeries.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanSeries_exact : atser q11EdgeS004G003082F04AtanRatio = q11EdgeS004G003082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082F04AtanRatio q11EdgeS004G003082F04AtanDown q11EdgeS004G003082F04AtanUp q11EdgeS004G003082F04AtanH0 q11EdgeS004G003082F04AtanP6 q11EdgeS004G003082F04AtanSeries
    q11EdgeS004G003082F04AtanDown_exact q11EdgeS004G003082F04AtanUp_exact q11EdgeS004G003082F04AtanH0_exact q11EdgeS004G003082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04AtanDown = N3.frac (23801093669) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G003082F04AtanUp = N3.frac (95204374677) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082F04AtanH0 = N3.frac (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7c1bb6754c1a0fce
  have hBridge7 : q11EdgeS004G003082F04AtanP6 = N3.frac (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9182a9f0d6486558
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23801093669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23801093669 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23801093669 : Int) * (8511767119575437628688111371921319646774937111273373290902498302229207332165951263242059163950928705287276653336530653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (202589366501729314512072980349803425410980271947001833562373147637470835220503402668913126781635882234083367179979607451542735857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) = N3.frac (202589366501729314512072980349803425410980271947001833562373147637470835220503402668913126781635882234083367179979607451542735857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23801093669 : Int) * (33049353019508635569125895661672921137760647406935688526348971049687888981303632794621002798068209432905012744683226956113361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) = N3.frac (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat)) = N3.frac (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((202589366501729314512072980349803425410980271947001833562373147637470835220503402668913126781635882234083367179979607451542735857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) - ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat))) = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((202589366501729314512072980349803425410980271947001833562373147637470835220503402668913126781635882234083367179979607451542735857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (786610746917173019535150567096997929240691221834558282874640434535390698858880753874754726951532544963681579115844266515639857343411509 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198993856703943410031255390330657060839628356801434162476457972905945945356451277761060357482860286608625335589526238875739490752676924377259042233952861 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) + ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat))) = N3.frac (198993856703943410031255390330657060839628356801434162476457972905945945356451277761060357482860286608625335589526238875739490752676924377259042233952861) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95204374677 : Int) * 274877906944 - (23801093669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G003082F04AtanUp - q11EdgeS004G003082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((198993856703943410031255390330657060839628356801434162476457972905945945356451277761060357482860286608625335589526238875739490752676924377259042233952861 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) + ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F04AtanUp - q11EdgeS004G003082F04AtanDown)) = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082F04AtanSeries.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e92c4e4b674e83c
  have hBridge52 : q11EdgeS004G003082F04AtanSeries.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fad29703fd5168f5
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) - ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat))) = q11EdgeS004G003082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanH0) + ((q11EdgeS004G003082F04AtanDown * q11EdgeS004G003082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G003082F04AtanUp - q11EdgeS004G003082F04AtanDown)) = q11EdgeS004G003082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_18d32fd60c479301 : q11EdgeS004G003082F04AtanShifted.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44c432982f1bd7d9 : q11EdgeS004G003082F04AtanShifted.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanShifted_exact : atanS q11EdgeS004G003082F04AtanReduced = q11EdgeS004G003082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082F04AtanReduced q11EdgeS004G003082F04AtanRatio q11EdgeS004G003082F04AtanIndex q11EdgeS004G003082F04AtanSeries q11EdgeS004G003082F04AtanShifted
    q11EdgeS004G003082F04AtanIndex_exact q11EdgeS004G003082F04AtanRatio_exact q11EdgeS004G003082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04AtanSeries.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e92c4e4b674e83c
  have hBridge5 : q11EdgeS004G003082F04AtanSeries.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fad29703fd5168f5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G003082F04AtanSeries.lo) = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G003082F04AtanSeries.hi) = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G003082F04AtanShifted.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18d32fd60c479301
  have hBridge17 : q11EdgeS004G003082F04AtanShifted.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44c432982f1bd7d9
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G003082F04AtanSeries.lo) = q11EdgeS004G003082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G003082F04AtanSeries.hi) = q11EdgeS004G003082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G003082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2bfcd7784a6eaf13 : q11EdgeS004G003082F04AtanPositive.lo = N3.frac (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d46e8d49f676a270 : q11EdgeS004G003082F04AtanPositive.hi = N3.frac (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G003082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082F04AtanPositive_exact : atanP q11EdgeS004G003082F04AtanMagnitude = q11EdgeS004G003082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082F04AtanMagnitude q11EdgeS004G003082F04AtanReduced q11EdgeS004G003082F04AtanShifted q11EdgeS004G003082F04AtanPositive
    q11EdgeS004G003082F04AtanReduced_exact q11EdgeS004G003082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04AtanMagnitude = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (1 : Int) * 125234212410000000000 < (1446325058156312761709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1321090845746312761708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082F04AtanShifted.lo = N3.frac (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_18d32fd60c479301
  have hBridge24 : q11EdgeS004G003082F04AtanShifted.hi = N3.frac (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_44c432982f1bd7d9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (198993856706038798852752709523283895458912527313431588082356228395570247821865159151976710088058896264907030297410049934027763391717952609602142853442141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F04AtanShifted.hi) = N3.frac (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (198993856703937958818779254321631682246198374605784524486290659417045624098239947503517265439235934558367561468989640562396217951909970993047652392195491 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F04AtanShifted.lo) = N3.frac (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082F04AtanPositive.lo = N3.frac (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bfcd7784a6eaf13
  have hBridge46 : q11EdgeS004G003082F04AtanPositive.hi = N3.frac (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d46e8d49f676a270
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082F04AtanShifted.hi) = q11EdgeS004G003082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082F04AtanShifted.lo) = q11EdgeS004G003082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082F04AtanValue_exact : atanI q11EdgeS004G003082F04AtanArgument = q11EdgeS004G003082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082F04AtanArgument q11EdgeS004G003082F04AtanMagnitude q11EdgeS004G003082F04AtanPositive q11EdgeS004G003082F04AtanValue
    q11EdgeS004G003082F04AtanMagnitude_exact q11EdgeS004G003082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04AtanArgument = N3.frac (1446325058156312761709) (125234212410000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (125234212410000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125234212409999999999 rfl
  have hInt7 : (0 : Int) * 125234212410000000000 ≤ (1446325058156312761709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1446325058156312761709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082F04AtanPositive.lo = N3.frac (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bfcd7784a6eaf13
  have hBridge10 : q11EdgeS004G003082F04AtanPositive.hi = N3.frac (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d46e8d49f676a270
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632141317206 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22047153533481697199197261077774501080687264340225937688977498538819288387750914353788662703843186560820257922942536741303206088902281981639031991451384978296052645888 rfl
  have hInt13 : (65230763839309956482992623111356441754080035207050932628395266726437114382161988717424735436249704406831478572173204346991930990674308534579426222194985275696173071063 : Int) * 1099511627776 < ((1632141317206 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21896335044325762195360253677235866495076986702381445276788353100657233479479192633186083675061499639459243362171138673798498306245699521992793314148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS004G003082F04AtanPositive.lo) = N3.frac (1632141317206) 1099511627776 := root129_rdn_cert (1632141317206 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632141317208 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22161473986531116316898883297588023714070495968702769223154107691646495203399764302362803640881272789507206143306243168847489989242065736356205391146226466087675887615 rfl
  have hInt17 : (65230763839350026826877910912553359704676673654918984183911447009103089829317043478560568756813709893749603281172304067582858401271019139143538154152388887132789228841 : Int) * 1099511627776 ≤ (1632141317208 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21782014591276343077658631457422343861693755073904613742611743947830026663830342684611942738023413410772295141807432246254214405905915767275619914453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS004G003082F04AtanPositive.hi) = N3.frac (1632141317208) 1099511627776 := root129_rup_cert (1632141317208 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082F04AtanValue.lo = N3.frac (816070658603) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G003082F04AtanValue.hi = N3.frac (204017664651) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632141317206 : Int) * 549755813888 = (816070658603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082F04AtanPositive.lo) = q11EdgeS004G003082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632141317208 : Int) * 137438953472 = (204017664651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082F04AtanPositive.hi) = q11EdgeS004G003082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082F04 : EV := ⟨⟨((3841940734315 : Rat) / 549755813888), ((7683881469907 : Rat) / 1099511627776)⟩, ⟨((2100170398633 : Rat) / 1099511627776), ((4200340797645 : Rat) / 2199023255552)⟩, ⟨((816070658603 : Rat) / 549755813888), ((204017664651 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G003082F04AtU_exact : edge q11EdgeS004G003082F04U q11EdgeS004G003082Y = q11EdgeS004G003082F04 := by
  refine q11Edge082_exact q11EdgeS004G003082F04U q11EdgeS004G003082Y q11EdgeS004G003082F04LogArgument q11EdgeS004G003082F04AtanArgument q11EdgeS004G003082F04LogValue q11EdgeS004G003082F04AtanValue q11EdgeS004G003082F04
    q11EdgeS004G003082F04LogArgument_exact q11EdgeS004G003082F04AtanArgument_exact q11EdgeS004G003082F04LogValue_exact q11EdgeS004G003082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082F04U = N3.frac (1446325058156312761709) (214953574453150205000) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (214953574453150205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214953574453150204999 rfl
  have hInt18 : (0 : Int) * 214953574453150205000 ≤ (1446325058156312761709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1446325058156312761709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082F04LogValue.lo = N3.frac (2100170398633) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G003082F04LogValue.hi = N3.frac (4200340797645) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2100170398633 : Int) * (1099511627776 : Int) = (2100170398633 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) = N3.frac (2100170398633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4200340797645 : Int) * (2199023255552 : Int) = (4200340797645 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) = N3.frac (4200340797645) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082F04AtanValue.lo = N3.frac (816070658603) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G003082F04AtanValue.hi = N3.frac (204017664651) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2100170398633 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1000658770857 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) - (1 : Rat)) = N3.frac (1000658770857) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1446325058156312761709 : Int) * (1000658770857 : Int) * (236343954543252790950578094080000 : Int) = (1447277854954374970706991074714613 : Int) * 214953574453150205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) - (1 : Rat))) = N3.frac (1447277854954374970706991074714613) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (816070658603 : Int) * (184643714486916242930139136 : Int) = (159687447189151087286296875 : Int) * 42990714890630041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.lo) = N3.frac (159687447189151087286296875) (184643714486916242930139136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (184643714486916242930139136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (236343954543252790950578094080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1447277854954374970706991074714613 : Int) * 184643714486916242930139136 + (159687447189151087286296875 : Int) * 236343954543252790950578094080000) * (236343954543252790950578094080000 : Int) = (1651677787356488362433451074714613 : Int) * 236343954543252790950578094080000 * 184643714486916242930139136 := rfl
  have hBridge57 : ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.lo)) = N3.frac (1651677787356488362433451074714613) (236343954543252790950578094080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4200340797645 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2001317542093 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) - (1 : Rat)) = N3.frac (2001317542093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1446325058156312761709 : Int) * (2001317542093 : Int) * (472687909086505581901156188160000 : Int) = (2894555710456907138455224686116937 : Int) * 214953574453150205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) - (1 : Rat))) = N3.frac (2894555710456907138455224686116937) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (204017664651 : Int) * (46160928621729060732534784 : Int) = (39921861797336691435796875 : Int) * 42990714890630041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.hi) = N3.frac (39921861797336691435796875) (46160928621729060732534784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (46160928621729060732534784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (472687909086505581901156188160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2894555710456907138455224686116937 : Int) * 46160928621729060732534784 + (39921861797336691435796875 : Int) * 472687909086505581901156188160000) * (472687909086505581901156188160000 : Int) = (3303355575261634858757784686116937 : Int) * 472687909086505581901156188160000 * 46160928621729060732534784 := rfl
  have hBridge77 : ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.hi)) = N3.frac (3303355575261634858757784686116937) (472687909086505581901156188160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (236343954543252790950578094080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7683881468630 : Int) * 236343954543252790950578094080000 ≤ (1651677787356488362433451074714613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163295187730060345784025573490688 rfl
  have hInt80 : (1651677787356488362433451074714613 : Int) * 1099511627776 < ((7683881468630 : Int)+1) * 236343954543252790950578094080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73048766813192445166552520589311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.lo))) = N3.frac (7683881468630) 1099511627776 := root129_rdn_cert (7683881468630 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (472687909086505581901156188160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7683881469907 : Int)-1) * 472687909086505581901156188160000 < (3303355575261634858757784686116937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432816267985808464409916040282111 rfl
  have hInt84 : (3303355575261634858757784686116937 : Int) * 1099511627776 ≤ (7683881469907 : Int) * 472687909086505581901156188160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39871641100697117491240147877888 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.hi))) = N3.frac (7683881469907) 1099511627776 := root129_rup_cert (7683881469907 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082F04.g.lo = N3.frac (3841940734315) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7683881468630 : Int) * 549755813888 = (3841940734315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.lo))) = q11EdgeS004G003082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082F04.g.hi = N3.frac (7683881469907) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7683881469907 : Int) * 1099511627776 = (7683881469907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082F04AtanValue.hi))) = q11EdgeS004G003082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082F04.l.lo = N3.frac (2100170398633) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2100170398633 : Int) * 1099511627776 = (2100170398633 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.lo) = q11EdgeS004G003082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082F04.l.hi = N3.frac (4200340797645) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4200340797645 : Int) * 2199023255552 = (4200340797645 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082F04LogValue.hi) = q11EdgeS004G003082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082F04.a.lo = N3.frac (816070658603) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816070658603 : Int) * 549755813888 = (816070658603 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G003082F04AtanValue.lo = q11EdgeS004G003082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082F04.a.hi = N3.frac (204017664651) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (204017664651 : Int) * 137438953472 = (204017664651 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G003082F04AtanValue.hi = q11EdgeS004G003082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082F04_exact : edge (q11EdgeS004G003082X + frequencyEdge 4) q11EdgeS004G003082Y = q11EdgeS004G003082F04 := by
  rw [q11EdgeS004G003082F04U_exact]
  exact q11EdgeS004G003082F04AtU_exact

end Li2Lean.P0.Q11Data
end
