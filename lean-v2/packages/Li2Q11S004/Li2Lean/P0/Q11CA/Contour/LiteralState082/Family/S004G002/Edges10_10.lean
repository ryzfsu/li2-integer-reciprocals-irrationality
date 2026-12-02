/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G002.Coordinates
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
def q11EdgeS004G002082F01U : Rat := ((800504052746429914261 : Rat) / 214242149019432445000)
def q11EdgeS004G002082F01LogArgument : Rat := ((655744189198020183321943788047683811176121 : Rat) / 45899698416464698554626229918678025000000)
def q11EdgeS004G002082F01AtanArgument : Rat := ((800504052746429914261 : Rat) / 122218864070000000000)
theorem q11EdgeS004G002082F01U_exact : q11EdgeS004G002082X + frequencyEdge 1 = q11EdgeS004G002082F01U := by
  have hBridge1 : q11EdgeS004G002082X = N3.frac (479140829217281246761) (214242149019432445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479140829217281246761 : Int) * 2 + (3 : Int) * 214242149019432445000) * (214242149019432445000 : Int) = (800504052746429914261 : Int) * 214242149019432445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G002082X + frequencyEdge 1) = N3.frac (800504052746429914261) (214242149019432445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G002082F01U = N3.frac (800504052746429914261) (214242149019432445000) := rfl
  have hInt9 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800504052746429914261 : Int) * 214242149019432445000 = (800504052746429914261 : Int) * 214242149019432445000 := rfl
  have hBridge12 : (q11EdgeS004G002082X + frequencyEdge 1) = q11EdgeS004G002082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G002082F01LogArgument_exact : q11EdgeS004G002082F01U ^ 2 + q11EdgeS004G002082Y ^ 2 = q11EdgeS004G002082F01LogArgument := by
  have hBridge1 : q11EdgeS004G002082F01U = N3.frac (800504052746429914261) (214242149019432445000) := rfl
  have hInt2 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800504052746429914261 : Int) * (800504052746429914261 : Int) * (45899698416464698554626229918678025000000 : Int) = (640806738463459046357043788047683811176121 : Int) * 214242149019432445000 * 214242149019432445000 := rfl
  have hBridge6 : (q11EdgeS004G002082F01U * q11EdgeS004G002082F01U) = N3.frac (640806738463459046357043788047683811176121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01U ^ 2) = (q11EdgeS004G002082F01U * q11EdgeS004G002082F01U) := pow_two q11EdgeS004G002082F01U
  have hBridge8 : (q11EdgeS004G002082F01U ^ 2) = N3.frac (640806738463459046357043788047683811176121) (45899698416464698554626229918678025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt10 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24443772814000000 : Int) * (24443772814000000 : Int) * (1835987936658587942185049196747121 : Int) = (597498029382445478596000000000000 : Int) * 42848429803886489 * 42848429803886489 := rfl
  have hBridge14 : (q11EdgeS004G002082Y * q11EdgeS004G002082Y) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G002082Y ^ 2) = (q11EdgeS004G002082Y * q11EdgeS004G002082Y) := pow_two q11EdgeS004G002082Y
  have hBridge16 : (q11EdgeS004G002082Y ^ 2) = N3.frac (597498029382445478596000000000000) (1835987936658587942185049196747121) := hBridge15.trans hBridge14
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1835987936658587942185049196747121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((640806738463459046357043788047683811176121 : Int) * 1835987936658587942185049196747121 + (597498029382445478596000000000000 : Int) * 45899698416464698554626229918678025000000) * (45899698416464698554626229918678025000000 : Int) = (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 * 1835987936658587942185049196747121 := rfl
  have hBridge21 : ((q11EdgeS004G002082F01U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G002082F01LogArgument = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := rfl
  have hInt23 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 = (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 := rfl
  have hBridge26 : ((q11EdgeS004G002082F01U ^ 2) + (q11EdgeS004G002082Y ^ 2)) = q11EdgeS004G002082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G002082F01AtanArgument_exact : q11EdgeS004G002082F01U / q11EdgeS004G002082Y = q11EdgeS004G002082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G002082F01U = N3.frac (800504052746429914261) (214242149019432445000) := rfl
  have hBridge2 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
  have hInt3 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (24443772814000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800504052746429914261 : Int) * 42848429803886489 * (122218864070000000000 : Int) = (800504052746429914261 : Int) * 214242149019432445000 * (24443772814000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G002082F01U / q11EdgeS004G002082Y) = N3.frac (800504052746429914261) (122218864070000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G002082F01AtanArgument = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hInt10 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800504052746429914261 : Int) * 122218864070000000000 = (800504052746429914261 : Int) * 122218864070000000000 := rfl
  have hBridge13 : (q11EdgeS004G002082F01U / q11EdgeS004G002082Y) = q11EdgeS004G002082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G002082F01LogK : Int := 4
def q11EdgeS004G002082F01LogDown : Rat := ((490879015647 : Rat) / 549755813888)
def q11EdgeS004G002082F01LogUp : Rat := ((981758031295 : Rat) / 1099511627776)
def q11EdgeS004G002082F01LogY : Rat := ((-58876798241 : Rat) / 1040634829535)
theorem q11EdgeS004G002082F01LogK_exact : logRed q11EdgeS004G002082F01LogArgument = q11EdgeS004G002082F01LogK := by
  have hBridge1 : q11EdgeS004G002082F01LogArgument = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := rfl
  have hInt2 : (45899698416464698554626229918678025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14065490826399930642061466166305447310281 : Int) * 655744189198020183321943788047683811176121 + (-200946067094883067032020664865363705567065 : Int) * 45899698416464698554626229918678025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G002082F01LogArgument.num = (655744189198020183321943788047683811176121 : Int) ∧ q11EdgeS004G002082F01LogArgument.den = (45899698416464698554626229918678025000000 : Nat) := N3.canonical hInt2 (14065490826399930642061466166305447310281) (-200946067094883067032020664865363705567065) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 655744189198020183321943788047683811176121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (655744189198020183321943788047683811176121 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 655744189198020183321943788047683811176121 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45899698416464698554626229918678025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45899698416464698554626229918678025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45899698416464698554626229918678025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (367197587331717588437009839349424200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (655744189198020183321943788047683811176121 : Int) * 1 * (367197587331717588437009839349424200000000 : Int) = (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G002082F01LogArgument / pow2z (3 : Int)) = N3.frac (655744189198020183321943788047683811176121) (367197587331717588437009839349424200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (367197587331717588437009839349424200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367197587331717588437009839349424199999999 rfl
  have hInt41 : (4 : Int) * 367197587331717588437009839349424200000000 < (655744189198020183321943788047683811176121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498442218267190196217792006745354633528362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G002082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G002082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G002082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 655744189198020183321943788047683811176121 : Int) - (Nat.log2 45899698416464698554626229918678025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G002082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G002082F01LogDown_exact : rdn (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK) = q11EdgeS004G002082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogArgument = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (734395174663435176874019678698848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (655744189198020183321943788047683811176121 : Int) * 1 * (734395174663435176874019678698848400000000 : Int) = (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK) = N3.frac (655744189198020183321943788047683811176121) (734395174663435176874019678698848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (734395174663435176874019678698848400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (981758031294 : Int) * 734395174663435176874019678698848400000000 ≤ (655744189198020183321943788047683811176121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381099465788104641084527643858392131536896 rfl
  have hInt18 : (655744189198020183321943788047683811176121 : Int) * 1099511627776 < ((981758031294 : Int)+1) * 734395174663435176874019678698848400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353295708875330535789492034840456268463103 rfl
  have hBridge19 : (rdn (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK)) = N3.frac (981758031294) 1099511627776 := root129_rdn_cert (981758031294 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F01LogDown = N3.frac (490879015647) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981758031294 : Int) * 549755813888 = (490879015647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK)) = q11EdgeS004G002082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F01LogUp_exact : rup (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK) = q11EdgeS004G002082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G002082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G002082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G002082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogArgument = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := rfl
  have hInt10 : (45899698416464698554626229918678025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (734395174663435176874019678698848400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (655744189198020183321943788047683811176121 : Int) * 1 * (734395174663435176874019678698848400000000 : Int) = (655744189198020183321943788047683811176121 : Int) * 45899698416464698554626229918678025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK) = N3.frac (655744189198020183321943788047683811176121) (734395174663435176874019678698848400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (734395174663435176874019678698848400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((981758031295 : Int)-1) * 734395174663435176874019678698848400000000 < (655744189198020183321943788047683811176121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381099465788104641084527643858392131536895 rfl
  have hInt18 : (655744189198020183321943788047683811176121 : Int) * 1099511627776 ≤ (981758031295 : Int) * 734395174663435176874019678698848400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353295708875330535789492034840456268463104 rfl
  have hBridge19 : (rup (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK)) = N3.frac (981758031295) 1099511627776 := root129_rup_cert (981758031295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G002082F01LogUp = N3.frac (981758031295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (981758031295 : Int) * 1099511627776 = (981758031295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G002082F01LogArgument / pow2z q11EdgeS004G002082F01LogK)) = q11EdgeS004G002082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G002082F01LogY_exact : logCoordinate q11EdgeS004G002082F01LogDown = q11EdgeS004G002082F01LogY := by
  have hBridge1 : q11EdgeS004G002082F01LogDown = N3.frac (490879015647) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((490879015647 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-58876798241 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G002082F01LogDown - (1 : Rat)) = N3.frac (-58876798241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((490879015647 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1040634829535 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G002082F01LogDown + (1 : Rat)) = N3.frac (1040634829535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-58876798241 : Int) * 549755813888 * (1040634829535 : Int) = (-58876798241 : Int) * 549755813888 * (1040634829535 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G002082F01LogDown - (1 : Rat)) / (q11EdgeS004G002082F01LogDown + (1 : Rat))) = N3.frac (-58876798241) (1040634829535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G002082F01LogDown = ((q11EdgeS004G002082F01LogDown - (1 : Rat)) / (q11EdgeS004G002082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G002082F01LogDown = N3.frac (-58876798241) (1040634829535) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt23 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-58876798241 : Int) * 1040634829535 = (-58876798241 : Int) * 1040634829535 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G002082F01LogDown = q11EdgeS004G002082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G002082F01LogH0 : Rat := ((147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084 : Rat) / 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875)
def q11EdgeS004G002082F01LogH1 : Rat := ((45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089 : Rat) / 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875)
def q11EdgeS004G002082F01LogH2 : Rat := ((25202850971521542582508423751263511428852070893548765364948835327798982944 : Rat) / 125726069638315913479945971750801011127432417028785527908219300281085171875)
def q11EdgeS004G002082F01LogH3 : Rat := ((16626978251376935661522681619705708240204028290649 : Rat) / 116099038834901936308093751186798669744975226811875)
def q11EdgeS004G002082F01LogH4 : Rat := ((11943327629194726377725204 : Rat) / 107209163995692512323306275)
def q11EdgeS004G002082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F01LogP1 : Rat := ((3466477371111420694081 : Rat) / 1082920848441338508316225)
def q11EdgeS004G002082F01LogP2 : Rat := ((12016465364427546270398214853171491788434561 : Rat) / 1172717563988908447556502537240390603484598250625)
def q11EdgeS004G002082F01LogP3 : Rat := ((41654805266532240426695672759998575870124456340008701795068533441 : Rat) / 1269960299376928418989353250008091021489216333624096241497164649303890625)
def q11EdgeS004G002082F01LogP4 : Rat := ((144395439854486842395677850354462576706291349112338452152948701050969550229958979262721 : Rat) / 1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625)
def q11EdgeS004G002082F01LogP5 : Rat := ((500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401 : Rat) / 1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625)
def q11EdgeS004G002082F01LogP6 : Rat := ((1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481 : Rat) / 1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625)
theorem q11EdgeS004G002082F01LogH6_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 6 0 = q11EdgeS004G002082F01LogH6 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G002082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G002082F01LogH5_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 5 1 = q11EdgeS004G002082F01LogH5 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1082920848441338508316225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH6)) = q11EdgeS004G002082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 5 0 q11EdgeS004G002082F01LogH6 q11EdgeS004G002082F01LogH5 q11EdgeS004G002082F01LogH6_exact hBridge32
theorem q11EdgeS004G002082F01LogH4_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 4 2 = q11EdgeS004G002082F01LogH4 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH4 = N3.frac (11943327629194726377725204) (107209163995692512323306275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11912129332854723591478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (1 : Int) * (11912129332854723591478475 : Int) = (3466477371111420694081 : Int) * 1082920848441338508316225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH5) = N3.frac (3466477371111420694081) (11912129332854723591478475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11912129332854723591478475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107209163995692512323306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11912129332854723591478475 + (3466477371111420694081 : Int) * 9) * (107209163995692512323306275 : Int) = (11943327629194726377725204 : Int) * 9 * 11912129332854723591478475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH5)) = N3.frac (11943327629194726377725204) (107209163995692512323306275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107209163995692512323306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107209163995692512323306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11943327629194726377725204 : Int) * 107209163995692512323306275 = (11943327629194726377725204 : Int) * 107209163995692512323306275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH5)) = q11EdgeS004G002082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 4 1 q11EdgeS004G002082F01LogH5 q11EdgeS004G002082F01LogH4 q11EdgeS004G002082F01LogH5_exact hBridge32
theorem q11EdgeS004G002082F01LogH3_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 3 3 = q11EdgeS004G002082F01LogH3 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH3 = N3.frac (16626978251376935661522681619705708240204028290649) (116099038834901936308093751186798669744975226811875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH4 = N3.frac (11943327629194726377725204) (107209163995692512323306275) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107209163995692512323306275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (11943327629194726377725204 : Int) * (116099038834901936308093751186798669744975226811875 : Int) = (41401274962373331795002878734469705207567317524 : Int) * 1082920848441338508316225 * 107209163995692512323306275 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH4) = N3.frac (41401274962373331795002878734469705207567317524) (116099038834901936308093751186798669744975226811875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116099038834901936308093751186798669744975226811875 + (41401274962373331795002878734469705207567317524 : Int) * 7) * (116099038834901936308093751186798669744975226811875 : Int) = (16626978251376935661522681619705708240204028290649 : Int) * 7 * 116099038834901936308093751186798669744975226811875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH4)) = N3.frac (16626978251376935661522681619705708240204028290649) (116099038834901936308093751186798669744975226811875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16626978251376935661522681619705708240204028290649 : Int) * 116099038834901936308093751186798669744975226811875 = (16626978251376935661522681619705708240204028290649 : Int) * 116099038834901936308093751186798669744975226811875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH4)) = q11EdgeS004G002082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 3 2 q11EdgeS004G002082F01LogH4 q11EdgeS004G002082F01LogH3 q11EdgeS004G002082F01LogH4_exact hBridge32
theorem q11EdgeS004G002082F01LogH2_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 2 4 = q11EdgeS004G002082F01LogH2 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH2 = N3.frac (25202850971521542582508423751263511428852070893548765364948835327798982944) (125726069638315913479945971750801011127432417028785527908219300281085171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH3 = N3.frac (16626978251376935661522681619705708240204028290649) (116099038834901936308093751186798669744975226811875) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116099038834901936308093751186798669744975226811875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (16626978251376935661522681619705708240204028290649 : Int) * (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) = (57637043858359886519229401103309203365587487791659783304975271581948569 : Int) * 1082920848441338508316225 * 116099038834901936308093751186798669744975226811875 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH3) = N3.frac (57637043858359886519229401103309203365587487791659783304975271581948569) (125726069638315913479945971750801011127432417028785527908219300281085171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125726069638315913479945971750801011127432417028785527908219300281085171875 + (57637043858359886519229401103309203365587487791659783304975271581948569 : Int) * 5) * (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) = (25202850971521542582508423751263511428852070893548765364948835327798982944 : Int) * 5 * 125726069638315913479945971750801011127432417028785527908219300281085171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH3)) = N3.frac (25202850971521542582508423751263511428852070893548765364948835327798982944) (125726069638315913479945971750801011127432417028785527908219300281085171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25202850971521542582508423751263511428852070893548765364948835327798982944 : Int) * 125726069638315913479945971750801011127432417028785527908219300281085171875 = (25202850971521542582508423751263511428852070893548765364948835327798982944 : Int) * 125726069638315913479945971750801011127432417028785527908219300281085171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH3)) = q11EdgeS004G002082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 2 3 q11EdgeS004G002082F01LogH3 q11EdgeS004G002082F01LogH2 q11EdgeS004G002082F01LogH3_exact hBridge32
theorem q11EdgeS004G002082F01LogH1_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 1 5 = q11EdgeS004G002082F01LogH1 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH1 = N3.frac (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089) (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH2 = N3.frac (25202850971521542582508423751263511428852070893548765364948835327798982944) (125726069638315913479945971750801011127432417028785527908219300281085171875) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125726069638315913479945971750801011127432417028785527908219300281085171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (25202850971521542582508423751263511428852070893548765364948835327798982944 : Int) * (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) = (87365112580272911949345286789820780810510626403106518810617115538803754113466896057666360754464 : Int) * 1082920848441338508316225 * 125726069638315913479945971750801011127432417028785527908219300281085171875 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH2) = N3.frac (87365112580272911949345286789820780810510626403106518810617115538803754113466896057666360754464) (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 + (87365112580272911949345286789820780810510626403106518810617115538803754113466896057666360754464 : Int) * 3) * (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) = (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089 : Int) * 3 * 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH2)) = N3.frac (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089) (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089 : Int) * 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 = (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089 : Int) * 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH2)) = q11EdgeS004G002082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 1 4 q11EdgeS004G002082F01LogH2 q11EdgeS004G002082F01LogH1 q11EdgeS004G002082F01LogH2_exact hBridge32
theorem q11EdgeS004G002082F01LogH0_exact : hsum (q11EdgeS004G002082F01LogY ^ 2) 0 6 = q11EdgeS004G002082F01LogH0 := by
  have hBridge1 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt2 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge6 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge8 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G002082F01LogH0 = N3.frac (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084) (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G002082F01LogH1 = N3.frac (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089) (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875) := rfl
  have hInt19 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3466477371111420694081 : Int) * (45471159113886899028027309947401276941704220654493618131672892063636458145025303098598406686145089 : Int) * (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) = (157624744106495775443155431918105293921484532953063321957690233736537234213701820001082783622730284692532015942649518209 : Int) * 1082920848441338508316225 * 136151382003919878348233893981834368482681130084271534838586824844292963172735508607622220976171875 := rfl
  have hBridge23 : ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH1) = N3.frac (157624744106495775443155431918105293921484532953063321957690233736537234213701820001082783622730284692532015942649518209) (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 + (157624744106495775443155431918105293921484532953063321957690233736537234213701820001082783622730284692532015942649518209 : Int) * 1) * (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) = (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084 : Int) * 1 * 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH1)) = N3.frac (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084) (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084 : Int) * 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 = (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084 : Int) * 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G002082F01LogY ^ 2) * q11EdgeS004G002082F01LogH1)) = q11EdgeS004G002082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 0 5 q11EdgeS004G002082F01LogH1 q11EdgeS004G002082F01LogH0 q11EdgeS004G002082F01LogH1_exact hBridge32
theorem q11EdgeS004G002082F01LogP0_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F01LogP0 := by
  have hBridge1 : q11EdgeS004G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G002082F01LogP1_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F01LogP1 := by
  have hBridge1 : q11EdgeS004G002082F01LogP1 = N3.frac (3466477371111420694081) (1082920848441338508316225) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3466477371111420694081 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP0 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3466477371111420694081 : Int) * 1082920848441338508316225 = (3466477371111420694081 : Int) * 1082920848441338508316225 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP0 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 0 q11EdgeS004G002082F01LogP0 q11EdgeS004G002082F01LogP1 q11EdgeS004G002082F01LogP0_exact hBridge19
theorem q11EdgeS004G002082F01LogP2_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F01LogP2 := by
  have hBridge1 : q11EdgeS004G002082F01LogP2 = N3.frac (12016465364427546270398214853171491788434561) (1172717563988908447556502537240390603484598250625) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP1 = N3.frac (3466477371111420694081) (1082920848441338508316225) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1172717563988908447556502537240390603484598250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3466477371111420694081 : Int) * (3466477371111420694081 : Int) * (1172717563988908447556502537240390603484598250625 : Int) = (12016465364427546270398214853171491788434561 : Int) * 1082920848441338508316225 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP1 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (12016465364427546270398214853171491788434561) (1172717563988908447556502537240390603484598250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1172717563988908447556502537240390603484598250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1172717563988908447556502537240390603484598250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12016465364427546270398214853171491788434561 : Int) * 1172717563988908447556502537240390603484598250625 = (12016465364427546270398214853171491788434561 : Int) * 1172717563988908447556502537240390603484598250625 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP1 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 1 q11EdgeS004G002082F01LogP1 q11EdgeS004G002082F01LogP2 q11EdgeS004G002082F01LogP1_exact hBridge19
theorem q11EdgeS004G002082F01LogP3_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F01LogP3 := by
  have hBridge1 : q11EdgeS004G002082F01LogP3 = N3.frac (41654805266532240426695672759998575870124456340008701795068533441) (1269960299376928418989353250008091021489216333624096241497164649303890625) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP2 = N3.frac (12016465364427546270398214853171491788434561) (1172717563988908447556502537240390603484598250625) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1172717563988908447556502537240390603484598250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1269960299376928418989353250008091021489216333624096241497164649303890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12016465364427546270398214853171491788434561 : Int) * (3466477371111420694081 : Int) * (1269960299376928418989353250008091021489216333624096241497164649303890625 : Int) = (41654805266532240426695672759998575870124456340008701795068533441 : Int) * 1172717563988908447556502537240390603484598250625 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP2 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (41654805266532240426695672759998575870124456340008701795068533441) (1269960299376928418989353250008091021489216333624096241497164649303890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1269960299376928418989353250008091021489216333624096241497164649303890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1269960299376928418989353250008091021489216333624096241497164649303890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41654805266532240426695672759998575870124456340008701795068533441 : Int) * 1269960299376928418989353250008091021489216333624096241497164649303890625 = (41654805266532240426695672759998575870124456340008701795068533441 : Int) * 1269960299376928418989353250008091021489216333624096241497164649303890625 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP2 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 2 q11EdgeS004G002082F01LogP2 q11EdgeS004G002082F01LogP3 q11EdgeS004G002082F01LogP2_exact hBridge19
theorem q11EdgeS004G002082F01LogP4_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F01LogP4 := by
  have hBridge1 : q11EdgeS004G002082F01LogP4 = N3.frac (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721) (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP3 = N3.frac (41654805266532240426695672759998575870124456340008701795068533441) (1269960299376928418989353250008091021489216333624096241497164649303890625) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1269960299376928418989353250008091021489216333624096241497164649303890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41654805266532240426695672759998575870124456340008701795068533441 : Int) * (3466477371111420694081 : Int) * (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 : Int) = (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721 : Int) * 1269960299376928418989353250008091021489216333624096241497164649303890625 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP3 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721) (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721 : Int) * 1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 = (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721 : Int) * 1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP3 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 3 q11EdgeS004G002082F01LogP3 q11EdgeS004G002082F01LogP4 q11EdgeS004G002082F01LogP3_exact hBridge19
theorem q11EdgeS004G002082F01LogP5_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F01LogP5 := by
  have hBridge1 : q11EdgeS004G002082F01LogP5 = N3.frac (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401) (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP4 = N3.frac (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721) (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144395439854486842395677850354462576706291349112338452152948701050969550229958979262721 : Int) * (3466477371111420694081 : Int) * (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 : Int) = (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401 : Int) * 1375266484888079579275089838200347156390718485699712473117038634790838011845813218258810312890625 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP4 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401) (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401 : Int) * 1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 = (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401 : Int) * 1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP4 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 4 q11EdgeS004G002082F01LogP4 q11EdgeS004G002082F01LogP5 q11EdgeS004G002082F01LogP4_exact hBridge19
theorem q11EdgeS004G002082F01LogP6_exact : (q11EdgeS004G002082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F01LogP6 := by
  have hBridge1 : q11EdgeS004G002082F01LogP6 = N3.frac (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481) (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625) := rfl
  have hBridge2 : q11EdgeS004G002082F01LogP5 = N3.frac (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401) (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625) := rfl
  have hBridge3 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hInt4 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge8 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge10 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge9.trans hBridge8
  have hInt11 : (1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (500543524747258812112578910081477333939682947203336866278865536696896616524087049317099033016101659468654401 : Int) * (3466477371111420694081 : Int) * (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 : Int) = (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481 : Int) * 1489304748647936382057866745546371572206593385031635645800466073691312119687082978070890229595624942540053895881337890625 * 1082920848441338508316225 := rfl
  have hBridge15 : (q11EdgeS004G002082F01LogP5 * (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481) (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481 : Int) * 1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 = (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481 : Int) * 1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 := rfl
  have hBridge19 : (q11EdgeS004G002082F01LogP5 * (q11EdgeS004G002082F01LogY ^ 2)) = q11EdgeS004G002082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01LogY ^ 2) 5 q11EdgeS004G002082F01LogP5 q11EdgeS004G002082F01LogP6 q11EdgeS004G002082F01LogP5_exact hBridge19
def q11EdgeS004G002082F01LogPositive : QI := ⟨((45686635901 : Rat) / 17179869184), ((1461972348833 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F01LogPositive_exact : logPos q11EdgeS004G002082F01LogArgument q11EdgeS004G002082F01LogK = q11EdgeS004G002082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G002082F01LogArgument q11EdgeS004G002082F01LogK q11EdgeS004G002082F01LogDown q11EdgeS004G002082F01LogUp q11EdgeS004G002082F01LogY q11EdgeS004G002082F01LogH0 q11EdgeS004G002082F01LogP6 q11EdgeS004G002082F01LogPositive
    q11EdgeS004G002082F01LogDown_exact q11EdgeS004G002082F01LogUp_exact q11EdgeS004G002082F01LogY_exact q11EdgeS004G002082F01LogH0_exact q11EdgeS004G002082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01LogDown = N3.frac (490879015647) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G002082F01LogUp = N3.frac (981758031295) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G002082F01LogY = N3.frac (-58876798241) (1040634829535) := rfl
  have hBridge7 : q11EdgeS004G002082F01LogH0 = N3.frac (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084) (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875) := rfl
  have hBridge8 : q11EdgeS004G002082F01LogP6 = N3.frac (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481) (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (490879015647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490879015646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G002082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1040634829535 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040634829534 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-58876798241 : Int) * 1 < (0 : Int) * 1040634829535 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58876798240 rfl
  have hBridge16 : q11EdgeS004G002082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G002082F01LogY) = N3.frac (58876798241) (1040634829535) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-58876798241) (1040634829535))
  have hInt18 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-58876798241 : Int) * (147598794860252197599171963241008890942374229651084992256203831529176437083234916649019215513589599596157867708195100690084 : Int) * (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) = (-8690144465601816428423312268404748929301339876684730915811560369514475591040852711150756162325712049098961855840172005594755537342244 : Int) * 1040634829535 * 147441170116145701823728807809090785648452745118131928934246141295439899849021214829018132729966869311465335692252451171875 := rfl
  have hBridge22 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0) = N3.frac (-8690144465601816428423312268404748929301339876684730915811560369514475591040852711150756162325712049098961855840172005594755537342244) (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8690144465601816428423312268404748929301339876684730915811560369514475591040852711150756162325712049098961855840172005594755537342244 : Int) * (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) = (-17380288931203632856846624536809497858602679753369461831623120739028951182081705422301512324651424098197923711680344011189511074684488 : Int) * 1 * 153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) = N3.frac (-17380288931203632856846624536809497858602679753369461831623120739028951182081705422301512324651424098197923711680344011189511074684488) (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1678334981015335909948379876564636095693737688575052392664276448602226055551881991461571214143818108001026038402001427194439903566197094913941097542724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58876798241 : Int) * (1735122801792722073413685273197012056423481908204383874812215829991608888907251230023699074006072732503706346632913150022535300481 : Int) * (1678334981015335909948379876564636095693737688575052392664276448602226055551881991461571214143818108001026038402001427194439903566197094913941097542724609375 : Int) = (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 1040634829535 * 1612799161993537656504707695435607487855557525811322923110829961215849355645007520876943655010660086767404257215611749992741802917380761962890625 := rfl
  have hBridge32 : ((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) = N3.frac (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921) (1678334981015335909948379876564636095693737688575052392664276448602226055551881991461571214143818108001026038402001427194439903566197094913941097542724609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1040634829535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-58876798241 : Int) * (-58876798241 : Int) * (1082920848441338508316225 : Int) = (3466477371111420694081 : Int) * 1040634829535 * 1040634829535 := rfl
  have hBridge37 : (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) = N3.frac (3466477371111420694081) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G002082F01LogY ^ 2) = (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogY) := pow_two q11EdgeS004G002082F01LogY
  have hBridge39 : (q11EdgeS004G002082F01LogY ^ 2) = N3.frac (3466477371111420694081) (1082920848441338508316225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1082920848441338508316225 - (3466477371111420694081 : Int) * 1) * (1082920848441338508316225 : Int) = (1079454371070227087622144 : Int) * 1 * 1082920848441338508316225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2)) = N3.frac (1079454371070227087622144) (1082920848441338508316225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1678334981015335909948379876564636095693737688575052392664276448602226055551881991461571214143818108001026038402001427194439903566197094913941097542724609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1082920848441338508316225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1672962556759945344157583571586797001210561410728932812441517625065723594979494044296407586052534496845295070464109640931301942673545438859519590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1079454371070227087622144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 1082920848441338508316225 * (1672962556759945344157583571586797001210561410728932812441517625065723594979494044296407586052534496845295070464109640931301942673545438859519590400000000000 : Int) = (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 1678334981015335909948379876564636095693737688575052392664276448602226055551881991461571214143818108001026038402001427194439903566197094913941097542724609375 * (1079454371070227087622144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))) = N3.frac (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921) (1672962556759945344157583571586797001210561410728932812441517625065723594979494044296407586052534496845295070464109640931301942673545438859519590400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1672962556759945344157583571586797001210561410728932812441517625065723594979494044296407586052534496845295070464109640931301942673545438859519590400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * (836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 : Int) = (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 1 * 1672962556759945344157583571586797001210561410728932812441517625065723594979494044296407586052534496845295070464109640931301942673545438859519590400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2)))) = N3.frac (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921) (836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G002082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G002082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G002082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G002082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((981758031295 : Int) * 549755813888 - (490879015647 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (981758031294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (490879015647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (981758031294 : Int) = (1 : Int) * 1099511627776 * (490879015647 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) / q11EdgeS004G002082F01LogDown) = N3.frac (1) (981758031294) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17380288931203632856846624536809497858602679753369461831623120739028951182081705422301512324651424098197923711680344011189511074684488 : Int) * 836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 - (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125) * (5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000 : Int) = (-625374295241708902648339926725070158023158667952032337168984437419681073020990320660700980510487683851842785184336704706756216542581302411127105965470612621 : Int) * 153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 * 836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) = N3.frac (-625374295241708902648339926725070158023158667952032337168984437419681073020990320660700980510487683851842785184336704706756216542581302411127105965470612621) (5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G002082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-625374295241708902648339926725070158023158667952032337168984437419681073020990320660700980510487683851842785184336704706756216542581302411127105965470612621 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000) * (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Int) = (716868564103763206483650025385288059531782371117324648570314674131369417607011675425300394166816321096439955310056480538208422966740179061661578192367415657227273287 : Int) * 5520776437307819635720025786236430103994852655405478281057008162716887863432330346178145033973363839589473732531561815073296410822699948236414648320000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogK : Rat) * L2.lo)) = N3.frac (716868564103763206483650025385288059531782371117324648570314674131369417607011675425300394166816321096439955310056480538208422966740179061661578192367415657227273287) (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17380288931203632856846624536809497858602679753369461831623120739028951182081705422301512324651424098197923711680344011189511074684488 : Int) * 836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 + (102158475124508730618564737958293443890089852364063191989032633184562313275174413632004412028754071880392281355417237223952575489720147253921 : Int) * 153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125) * (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) = (-3126871476208537770782341416049129964843088092392864939914666158927734088951161422190828741041138706968020028152939417643211625175249731185653208297634304319 : Int) * 153432416930256218568558966532481966546616846852510023304129967470711624252223664130193898724873077232134352429168680745430051611328125 * 836481278379972672078791785793398500605280705364466406220758812532861797489747022148203793026267248422647535232054820465650971336772719429759795200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) = N3.frac (-3126871476208537770782341416049129964843088092392864939914666158927734088951161422190828741041138706968020028152939417643211625175249731185653208297634304319) (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (981758031294 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3126871476208537770782341416049129964843088092392864939914666158927734088951161422190828741041138706968020028152939417643211625175249731185653208297634304319 : Int) * 981758031294 + (1 : Int) * 27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000) * (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) = (-3126871476180420983033576096725286180518626500157025562136568192608654149878297410926387521085235940838438546831855716567524472523768686998933361897634304319 : Int) * 27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 * 981758031294 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) / q11EdgeS004G002082F01LogDown)) = N3.frac (-3126871476180420983033576096725286180518626500157025562136568192608654149878297410926387521085235940838438546831855716567524472523768686998933361897634304319) (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G002082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3126871476180420983033576096725286180518626500157025562136568192608654149878297410926387521085235940838438546831855716567524472523768686998933361897634304319 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000) * (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Int) = (716868564104037850334417008448239436507481271071698327533090563268067276794978417179513823256033597320505758823428502840533091764003548801487438506294883994636729273 : Int) * 27603882186539098178600128931182150519974263277027391405285040813584439317161651730890725169866819197947368662657809075366482054113499741182073241600000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) / q11EdgeS004G002082F01LogDown)) + ((q11EdgeS004G002082F01LogK : Rat) * L2.hi)) = N3.frac (716868564104037850334417008448239436507481271071698327533090563268067276794978417179513823256033597320505758823428502840533091764003548801487438506294883994636729273) (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2923944697664 : Int) * 269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 ≤ (716868564103763206483650025385288059531782371117324648570314674131369417607011675425300394166816321096439955310056480538208422966740179061661578192367415657227273287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102772111472511322172298200795180881124596763122346814122803590574619799802141450654537643839160184189509336161999107955621135897286902718246672340348110571372019712 rfl
  have hInt115 : (716868564103763206483650025385288059531782371117324648570314674131369417607011675425300394166816321096439955310056480538208422966740179061661578192367415657227273287 : Int) * 1099511627776 < ((2923944697664 : Int)+1) * 269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166797050505409558478093683298394807547026901692373805069433136120540740404515304529942094147820472040445435934268558796004665412415243191734511659651889428627980287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogK : Rat) * L2.lo))) = N3.frac (2923944697664) 1099511627776 := root129_rdn_cert (2923944697664 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2923944697666 : Int)-1) * 269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 < (716868564104037850334417008448239436507481271071698327533090563268067276794978417179513823256033597320505758823428502840533091764003548801487438506294883994636729273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135177056910064815144197093992910676538948985238991371106945397135209037521717819874094416715794053884606588351703219323119131402458045354254563604119456752859086847 rfl
  have hInt119 : (716868564104037850334417008448239436507481271071698327533090563268067276794978417179513823256033597320505758823428502840533091764003548801487438506294883994636729273 : Int) * 1099511627776 ≤ (2923944697666 : Int) * 269569161977920880650391884093575688671623664814720619192236726695160540206656755184479737986980656229954772096267666751625801309702145909981184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134392105067856065506194790100665012132674679575729248085291329559951502684938935310385321271186602345348183744564447428506669907244100555726620395880543247140913152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) / q11EdgeS004G002082F01LogDown)) + ((q11EdgeS004G002082F01LogK : Rat) * L2.hi))) = N3.frac (2923944697666) 1099511627776 := root129_rup_cert (2923944697666 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G002082F01LogPositive.lo = N3.frac (45686635901) (17179869184) := rfl
  have hBridge122 : q11EdgeS004G002082F01LogPositive.hi = N3.frac (1461972348833) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2923944697664 : Int) * 17179869184 = (45686635901 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogK : Rat) * L2.lo))) = q11EdgeS004G002082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2923944697666 : Int) * 549755813888 = (1461972348833 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G002082F01LogY * q11EdgeS004G002082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G002082F01LogY) * q11EdgeS004G002082F01LogP6) / ((1 : Rat) - (q11EdgeS004G002082F01LogY ^ 2))))) + ((q11EdgeS004G002082F01LogUp - q11EdgeS004G002082F01LogDown) / q11EdgeS004G002082F01LogDown)) + ((q11EdgeS004G002082F01LogK : Rat) * L2.hi))) = q11EdgeS004G002082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G002082F01LogValue : QI := ⟨((45686635901 : Rat) / 17179869184), ((1461972348833 : Rat) / 549755813888)⟩
theorem q11EdgeS004G002082F01LogValue_exact : logI q11EdgeS004G002082F01LogArgument = q11EdgeS004G002082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G002082F01LogArgument q11EdgeS004G002082F01LogK q11EdgeS004G002082F01LogPositive q11EdgeS004G002082F01LogValue q11EdgeS004G002082F01LogK_exact q11EdgeS004G002082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01LogArgument = N3.frac (655744189198020183321943788047683811176121) (45899698416464698554626229918678025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45899698416464698554626229918678025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45899698416464698554626229918678024999999 rfl
  have hInt7 : (0 : Int) * 45899698416464698554626229918678025000000 < (655744189198020183321943788047683811176121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655744189198020183321943788047683811176120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G002082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F01LogPositive.lo = N3.frac (45686635901) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G002082F01LogPositive.hi = N3.frac (1461972348833) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G002082F01LogValue.lo = N3.frac (45686635901) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G002082F01LogValue.hi = N3.frac (1461972348833) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45686635901 : Int) * 17179869184 = (45686635901 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G002082F01LogPositive.lo = q11EdgeS004G002082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1461972348833 : Int) * 549755813888 = (1461972348833 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G002082F01LogPositive.hi = q11EdgeS004G002082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G002082F01AtanMagnitude : Rat := ((800504052746429914261 : Rat) / 122218864070000000000)
def q11EdgeS004G002082F01AtanReduced : Rat := ((122218864070000000000 : Rat) / 800504052746429914261)
def q11EdgeS004G002082F01AtanRatio : Rat := ((-311628596466429914261 : Rat) / 3324235075055719657044)
def q11EdgeS004G002082F01AtanDown : Rat := ((-103073115357 : Rat) / 1099511627776)
def q11EdgeS004G002082F01AtanUp : Rat := ((-25768278839 : Rat) / 274877906944)
def q11EdgeS004G002082F01AtanIndex : Nat := 1
theorem q11EdgeS004G002082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G002082F01AtanArgument = q11EdgeS004G002082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G002082F01AtanArgument = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (0 : Int) * 122218864070000000000 ≤ (800504052746429914261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800504052746429914261 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G002082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G002082F01AtanMagnitude = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800504052746429914261 : Int) * 122218864070000000000 = (800504052746429914261 : Int) * 122218864070000000000 := rfl
  have hBridge11 : q11EdgeS004G002082F01AtanArgument = q11EdgeS004G002082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G002082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G002082F01AtanMagnitude = q11EdgeS004G002082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G002082F01AtanMagnitude = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt5 : (1 : Int) * 122218864070000000000 < (800504052746429914261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678285188676429914260 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (122218864070000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 122218864070000000000 * (800504052746429914261 : Int) = (122218864070000000000 : Int) * 1 * (800504052746429914261 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G002082F01AtanMagnitude) = N3.frac (122218864070000000000) (800504052746429914261) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G002082F01AtanReduced = N3.frac (122218864070000000000) (800504052746429914261) := rfl
  have hInt14 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (122218864070000000000 : Int) * 800504052746429914261 = (122218864070000000000 : Int) * 800504052746429914261 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G002082F01AtanMagnitude) = q11EdgeS004G002082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G002082F01AtanIndex_exact : atIdx q11EdgeS004G002082F01AtanReduced = q11EdgeS004G002082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G002082F01AtanReduced = N3.frac (122218864070000000000) (800504052746429914261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (800504052746429914261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800504052746429914260 rfl
  have hInt12 : (1 : Int) * 800504052746429914261 ≤ (122218864070000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177246859813570085739 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G002082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (800504052746429914261 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800504052746429914260 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (122218864070000000000 : Int) * 8 < (3 : Int) * 800504052746429914261 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1423761245679289742782 rfl
  have hBridge25 : q11EdgeS004G002082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G002082F01AtanIndex]
theorem q11EdgeS004G002082F01AtanRatio_exact : (q11EdgeS004G002082F01AtanReduced - (q11EdgeS004G002082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G002082F01AtanReduced * ((q11EdgeS004G002082F01AtanIndex : Rat) / 4)) = q11EdgeS004G002082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G002082F01AtanReduced = N3.frac (122218864070000000000) (800504052746429914261) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G002082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G002082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G002082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3202016210985719657044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((122218864070000000000 : Int) * 4 - (1 : Int) * 800504052746429914261) * (3202016210985719657044 : Int) = (-311628596466429914261 : Int) * 800504052746429914261 * 4 := rfl
  have hBridge16 : (q11EdgeS004G002082F01AtanReduced - ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-311628596466429914261) (3202016210985719657044) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (122218864070000000000 : Int) * (1 : Int) * (800504052746429914261 : Int) = (30554716017500000000 : Int) * 800504052746429914261 * 4 := rfl
  have hBridge22 : (q11EdgeS004G002082F01AtanReduced * ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (30554716017500000000) (800504052746429914261) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 800504052746429914261 + (30554716017500000000 : Int) * 1) * (800504052746429914261 : Int) = (831058768763929914261 : Int) * 1 * 800504052746429914261 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G002082F01AtanReduced * ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (831058768763929914261) (800504052746429914261) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3202016210985719657044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (800504052746429914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3324235075055719657044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (831058768763929914261 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-311628596466429914261 : Int) * 800504052746429914261 * (3324235075055719657044 : Int) = (-311628596466429914261 : Int) * 3202016210985719657044 * (831058768763929914261 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G002082F01AtanReduced - ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F01AtanReduced * ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-311628596466429914261) (3324235075055719657044) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G002082F01AtanRatio = N3.frac (-311628596466429914261) (3324235075055719657044) := rfl
  have hInt35 : (3324235075055719657044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3324235075055719657044 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-311628596466429914261 : Int) * 3324235075055719657044 = (-311628596466429914261 : Int) * 3324235075055719657044 := rfl
  have hBridge38 : ((q11EdgeS004G002082F01AtanReduced - ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G002082F01AtanReduced * ((q11EdgeS004G002082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G002082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G002082F01AtanDown_exact : rdn q11EdgeS004G002082F01AtanRatio = q11EdgeS004G002082F01AtanDown := by
  have hBridge1 : q11EdgeS004G002082F01AtanRatio = N3.frac (-311628596466429914261) (3324235075055719657044) := rfl
  have hInt2 : 0 < (3324235075055719657044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103073115357 : Int) * 3324235075055719657044 ≤ (-311628596466429914261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2649148644616463511172 rfl
  have hInt4 : (-311628596466429914261 : Int) * 1099511627776 < ((-103073115357 : Int)+1) * 3324235075055719657044 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 675086430439256145871 rfl
  have hBridge5 : (rdn q11EdgeS004G002082F01AtanRatio) = N3.frac (-103073115357) 1099511627776 := root129_rdn_cert (-103073115357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103073115357 : Int) * 1099511627776 = (-103073115357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G002082F01AtanRatio) = q11EdgeS004G002082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G002082F01AtanUp_exact : rup q11EdgeS004G002082F01AtanRatio = q11EdgeS004G002082F01AtanUp := by
  have hBridge1 : q11EdgeS004G002082F01AtanRatio = N3.frac (-311628596466429914261) (3324235075055719657044) := rfl
  have hInt2 : 0 < (3324235075055719657044 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103073115356 : Int)-1) * 3324235075055719657044 < (-311628596466429914261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2649148644616463511171 rfl
  have hInt4 : (-311628596466429914261 : Int) * 1099511627776 ≤ (-103073115356 : Int) * 3324235075055719657044 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 675086430439256145872 rfl
  have hBridge5 : (rup q11EdgeS004G002082F01AtanRatio) = N3.frac (-103073115356) 1099511627776 := root129_rup_cert (-103073115356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G002082F01AtanUp = N3.frac (-25768278839) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103073115356 : Int) * 274877906944 = (-25768278839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G002082F01AtanRatio) = q11EdgeS004G002082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G002082F01AtanH0 : Rat := ((991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G002082F01AtanH1 : Rat := ((818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G002082F01AtanH2 : Rat := ((135199029118227939583917984582742874064631465392444403646830250474670398357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G002082F01AtanH3 : Rat := ((15967423040040666787203333666101619988056633894071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G002082F01AtanH4 : Rat := ((13202567411776344058630895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G002082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G002082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G002082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G002082F01AtanP1 : Rat := ((10624067109397429237449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G002082F01AtanP2 : Rat := ((112870801944980247660631693928661293624027601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G002082F01AtanP3 : Rat := ((1199146974554976033573241979511577462248132068822674684169558829849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G002082F01AtanP4 : Rat := ((12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G002082F01AtanP5 : Rat := ((135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G002082F01AtanP6 : Rat := ((1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G002082F01AtanH6_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 6 0 = q11EdgeS004G002082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G002082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G002082F01AtanH5_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 5 1 = q11EdgeS004G002082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10624067109397429237449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH6)) = q11EdgeS004G002082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 5 0 q11EdgeS004G002082F01AtanH6 q11EdgeS004G002082F01AtanH5 q11EdgeS004G002082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0512e30c31fe8017 : q11EdgeS004G002082F01AtanH4 = N3.frac (13202567411776344058630895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanH4_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 4 2 = q11EdgeS004G002082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH4 = N3.frac (13202567411776344058630895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0512e30c31fe8017
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10624067109397429237449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10624067109397429237449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH5) = N3.frac (-10624067109397429237449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10624067109397429237449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13202567411776344058630895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH5)) = N3.frac (13202567411776344058630895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13202567411776344058630895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13202567411776344058630895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH5)) = q11EdgeS004G002082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 4 1 q11EdgeS004G002082F01AtanH5 q11EdgeS004G002082F01AtanH4 q11EdgeS004G002082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6fe049e2c6b74523 : q11EdgeS004G002082F01AtanH3 = N3.frac (15967423040040666787203333666101619988056633894071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanH3_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 3 3 = q11EdgeS004G002082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH3 = N3.frac (15967423040040666787203333666101619988056633894071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fe049e2c6b74523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH4 = N3.frac (13202567411776344058630895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0512e30c31fe8017
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10624067109397429237449 : Int) * (13202567411776344058630895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15584995799895044719599927682499032594089154095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH4) = N3.frac (-15584995799895044719599927682499032594089154095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15584995799895044719599927682499032594089154095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15967423040040666787203333666101619988056633894071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH4)) = N3.frac (15967423040040666787203333666101619988056633894071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15967423040040666787203333666101619988056633894071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15967423040040666787203333666101619988056633894071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH4)) = q11EdgeS004G002082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 3 2 q11EdgeS004G002082F01AtanH4 q11EdgeS004G002082F01AtanH3 q11EdgeS004G002082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ca456777f89ac800 : q11EdgeS004G002082F01AtanH2 = N3.frac (135199029118227939583917984582742874064631465392444403646830250474670398357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanH2_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 2 4 = q11EdgeS004G002082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH2 = N3.frac (135199029118227939583917984582742874064631465392444403646830250474670398357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca456777f89ac800
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH3 = N3.frac (15967423040040666787203333666101619988056633894071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6fe049e2c6b74523
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10624067109397429237449 : Int) * (15967423040040666787203333666101619988056633894071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-169638973941530758799184594892370330816958933395651225706685404972264879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH3) = N3.frac (-169638973941530758799184594892370330816958933395651225706685404972264879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-169638973941530758799184594892370330816958933395651225706685404972264879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135199029118227939583917984582742874064631465392444403646830250474670398357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH3)) = N3.frac (135199029118227939583917984582742874064631465392444403646830250474670398357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135199029118227939583917984582742874064631465392444403646830250474670398357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135199029118227939583917984582742874064631465392444403646830250474670398357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH3)) = q11EdgeS004G002082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 2 3 q11EdgeS004G002082F01AtanH3 q11EdgeS004G002082F01AtanH2 q11EdgeS004G002082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9c6564a8ebbfdce9 : q11EdgeS004G002082F01AtanH1 = N3.frac (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanH1_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 1 5 = q11EdgeS004G002082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH1 = N3.frac (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c6564a8ebbfdce9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH2 = N3.frac (135199029118227939583917984582742874064631465392444403646830250474670398357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ca456777f89ac800
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10624067109397429237449 : Int) * (135199029118227939583917984582742874064631465392444403646830250474670398357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1436363558477430772344644682254090624310656730566685488327539529041664717952625266621635572471293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH2) = N3.frac (-1436363558477430772344644682254090624310656730566685488327539529041664717952625266621635572471293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1436363558477430772344644682254090624310656730566685488327539529041664717952625266621635572471293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH2)) = N3.frac (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH2)) = q11EdgeS004G002082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 1 4 q11EdgeS004G002082F01AtanH2 q11EdgeS004G002082F01AtanH1 q11EdgeS004G002082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d98471e9163ba3f4 : q11EdgeS004G002082F01AtanH0 = N3.frac (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanH0_exact : hsum (-q11EdgeS004G002082F01AtanDown ^ 2) 0 6 = q11EdgeS004G002082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge8 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (-10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G002082F01AtanH0 = N3.frac (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d98471e9163ba3f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G002082F01AtanH1 = N3.frac (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9c6564a8ebbfdce9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10624067109397429237449 : Int) * (818045918154118089405049422828515292249109270915611259964628400424429600271688735958975496753167881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2896991577679329117333455056507736220630726281657638259769908276477974841408598482524766095315975171169737838440303058523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH1) = N3.frac (-2896991577679329117333455056507736220630726281657638259769908276477974841408598482524766095315975171169737838440303058523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2896991577679329117333455056507736220630726281657638259769908276477974841408598482524766095315975171169737838440303058523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH1)) = N3.frac (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G002082F01AtanDown ^ 2)) * q11EdgeS004G002082F01AtanH1)) = q11EdgeS004G002082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G002082F01AtanDown ^ 2) 0 5 q11EdgeS004G002082F01AtanH1 q11EdgeS004G002082F01AtanH0 q11EdgeS004G002082F01AtanH1_exact hBridge33
theorem q11EdgeS004G002082F01AtanP0_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G002082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G002082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d8d1ef80eaaf9d16 : q11EdgeS004G002082F01AtanP1 = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP1_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G002082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP1 = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8d1ef80eaaf9d16
  have hBridge2 : q11EdgeS004G002082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP0 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10624067109397429237449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10624067109397429237449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP0 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 0 q11EdgeS004G002082F01AtanP0 q11EdgeS004G002082F01AtanP1 q11EdgeS004G002082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_79cac7e13aaf26a7 : q11EdgeS004G002082F01AtanP2 = N3.frac (112870801944980247660631693928661293624027601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP2_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G002082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP2 = N3.frac (112870801944980247660631693928661293624027601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79cac7e13aaf26a7
  have hBridge2 : q11EdgeS004G002082F01AtanP1 = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d8d1ef80eaaf9d16
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10624067109397429237449 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (112870801944980247660631693928661293624027601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP1 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (112870801944980247660631693928661293624027601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112870801944980247660631693928661293624027601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (112870801944980247660631693928661293624027601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP1 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 1 q11EdgeS004G002082F01AtanP1 q11EdgeS004G002082F01AtanP2 q11EdgeS004G002082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1901874e4aec9720 : q11EdgeS004G002082F01AtanP3 = N3.frac (1199146974554976033573241979511577462248132068822674684169558829849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP3_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G002082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP3 = N3.frac (1199146974554976033573241979511577462248132068822674684169558829849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1901874e4aec9720
  have hBridge2 : q11EdgeS004G002082F01AtanP2 = N3.frac (112870801944980247660631693928661293624027601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_79cac7e13aaf26a7
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112870801944980247660631693928661293624027601 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1199146974554976033573241979511577462248132068822674684169558829849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP2 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (1199146974554976033573241979511577462248132068822674684169558829849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1199146974554976033573241979511577462248132068822674684169558829849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1199146974554976033573241979511577462248132068822674684169558829849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP2 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 2 q11EdgeS004G002082F01AtanP2 q11EdgeS004G002082F01AtanP3 q11EdgeS004G002082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f753b6f8a1b6361 : q11EdgeS004G002082F01AtanP4 = N3.frac (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP4_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G002082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP4 = N3.frac (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f753b6f8a1b6361
  have hBridge2 : q11EdgeS004G002082F01AtanP3 = N3.frac (1199146974554976033573241979511577462248132068822674684169558829849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1901874e4aec9720
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1199146974554976033573241979511577462248132068822674684169558829849 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP3 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP3 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 3 q11EdgeS004G002082F01AtanP3 q11EdgeS004G002082F01AtanP4 q11EdgeS004G002082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ae33aca0a85b241 : q11EdgeS004G002082F01AtanP5 = N3.frac (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP5_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G002082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP5 = N3.frac (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ae33aca0a85b241
  have hBridge2 : q11EdgeS004G002082F01AtanP4 = N3.frac (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6f753b6f8a1b6361
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12739817931702956858255419388178486183984110621355472178829611330169393014106632809815201 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP4 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP4 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 4 q11EdgeS004G002082F01AtanP4 q11EdgeS004G002082F01AtanP5 q11EdgeS004G002082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0af0077e98b05039 : q11EdgeS004G002082F01AtanP6 = N3.frac (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanP6_exact : (q11EdgeS004G002082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G002082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G002082F01AtanP6 = N3.frac (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0af0077e98b05039
  have hBridge2 : q11EdgeS004G002082F01AtanP5 = N3.frac (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ae33aca0a85b241
  have hBridge3 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103073115357 : Int) * (-103073115357 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10624067109397429237449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G002082F01AtanDown ^ 2) = (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanDown) := pow_two q11EdgeS004G002082F01AtanDown
  have hBridge10 : (q11EdgeS004G002082F01AtanDown ^ 2) = N3.frac (10624067109397429237449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135348680667916968441673178749102954596591978120168211973246006730901974711914923087093516089901808576038662249 : Int) * (10624067109397429237449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G002082F01AtanP5 * (q11EdgeS004G002082F01AtanDown ^ 2)) = N3.frac (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G002082F01AtanP5 * (q11EdgeS004G002082F01AtanDown ^ 2)) = q11EdgeS004G002082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G002082F01AtanDown ^ 2) 5 q11EdgeS004G002082F01AtanP5 q11EdgeS004G002082F01AtanP6 q11EdgeS004G002082F01AtanP5_exact hBridge19
def q11EdgeS004G002082F01AtanSeries : QI := ⟨((-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837 : Rat) / (5005 * 2 ^ 520)), ((-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G002082F01AtanShifted : QI := ⟨((248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211 : Rat) / (477313995361328125 * 2 ^ 520)), ((248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082F01AtanPositive : QI := ⟨((2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G002082F01AtanValue : QI := ⟨((1560524698717 : Rat) / 1099511627776), ((1560524698719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_46a93986f1d8580d : q11EdgeS004G002082F01AtanSeries.lo = N3.frac (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_208fa465ab9f8e2a : q11EdgeS004G002082F01AtanSeries.hi = N3.frac (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanSeries_exact : atser q11EdgeS004G002082F01AtanRatio = q11EdgeS004G002082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G002082F01AtanRatio q11EdgeS004G002082F01AtanDown q11EdgeS004G002082F01AtanUp q11EdgeS004G002082F01AtanH0 q11EdgeS004G002082F01AtanP6 q11EdgeS004G002082F01AtanSeries
    q11EdgeS004G002082F01AtanDown_exact q11EdgeS004G002082F01AtanUp_exact q11EdgeS004G002082F01AtanH0_exact q11EdgeS004G002082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01AtanDown = N3.frac (-103073115357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G002082F01AtanUp = N3.frac (-25768278839) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G002082F01AtanH0 = N3.frac (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d98471e9163ba3f4
  have hBridge7 : q11EdgeS004G002082F01AtanP6 = N3.frac (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0af0077e98b05039
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-103073115357 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103073115356 rfl
  have hBridge11 : q11EdgeS004G002082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-103073115357 : Int) * (991269211485780477900195426164651835396306003957593414180033943991671359635075261449888694917537089931652983371067481891237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-102173205785316280563785432293912934705545224557592724515882118275229219098899145846801312526045480072851351200699241297206979828426609 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) = N3.frac (-102173205785316280563785432293912934705545224557592724515882118275229219098899145846801312526045480072851351200699241297206979828426609) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G002082F01AtanDown) = N3.frac (103073115357) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-103073115357) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (103073115357 : Int) * (1437953466584352338911749452042844432448305057177843169650791833047505235484351777929579596034955152645668365023621882211762133362801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) = N3.frac (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat)) = N3.frac (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-102173205785316280563785432293912934705545224557592724515882118275229219098899145846801312526045480072851351200699241297206979828426609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) - (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat))) = N3.frac (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-102173205785316280563785432293912934705545224557592724515882118275229219098899145846801312526045480072851351200699241297206979828426609 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (148214343539246993399783511113093643492149341097618309889870588014098991998140040574903604324624392252968519134445362295162424674348405805634957 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1605757745106622462923514525162183402291834515045431502688442475946319053117712901031407924187716961088124369525324258412434917979920918670431678619694246024947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) + (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat))) = N3.frac (-1605757745106622462923514525162183402291834515045431502688442475946319053117712901031407924187716961088124369525324258412434917979920918670431678619694246024947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25768278839 : Int) * 1099511627776 - (-103073115357 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G002082F01AtanUp - q11EdgeS004G002082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1605757745106622462923514525162183402291834515045431502688442475946319053117712901031407924187716961088124369525324258412434917979920918670431678619694246024947 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) + (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F01AtanUp - q11EdgeS004G002082F01AtanDown)) = N3.frac (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G002082F01AtanSeries.lo = N3.frac (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46a93986f1d8580d
  have hBridge53 : q11EdgeS004G002082F01AtanSeries.hi = N3.frac (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208fa465ab9f8e2a
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) - (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat))) = q11EdgeS004G002082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G002082F01AtanDown * q11EdgeS004G002082F01AtanH0) + (((-q11EdgeS004G002082F01AtanDown) * q11EdgeS004G002082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G002082F01AtanUp - q11EdgeS004G002082F01AtanDown)) = q11EdgeS004G002082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ab88febc0c0db41b : q11EdgeS004G002082F01AtanShifted.lo = N3.frac (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2de8e1557152ebc8 : q11EdgeS004G002082F01AtanShifted.hi = N3.frac (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanShifted_exact : atanS q11EdgeS004G002082F01AtanReduced = q11EdgeS004G002082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G002082F01AtanReduced q11EdgeS004G002082F01AtanRatio q11EdgeS004G002082F01AtanIndex q11EdgeS004G002082F01AtanSeries q11EdgeS004G002082F01AtanShifted
    q11EdgeS004G002082F01AtanIndex_exact q11EdgeS004G002082F01AtanRatio_exact q11EdgeS004G002082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G002082F01AtanSeries.lo = N3.frac (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46a93986f1d8580d
  have hBridge9 : q11EdgeS004G002082F01AtanSeries.hi = N3.frac (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208fa465ab9f8e2a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1605757745106736587968039745347101235595391597150920457681087642044934253470483757255246492018959636863454330307359044172168440908888193737430926892164584941837 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G002082F01AtanSeries.lo) = N3.frac (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1605757745090998111429182984044118508156719717685159768984404295336268972534787915478614997259014829042291592209669324622172277832329201552156840751736263694067 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G002082F01AtanSeries.hi) = N3.frac (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G002082F01AtanShifted.lo = N3.frac (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab88febc0c0db41b
  have hBridge21 : q11EdgeS004G002082F01AtanShifted.hi = N3.frac (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de8e1557152ebc8
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G002082F01AtanSeries.lo) = q11EdgeS004G002082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G002082F01AtanSeries.hi) = q11EdgeS004G002082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G002082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f01565f5fe2b2a10 : q11EdgeS004G002082F01AtanPositive.lo = N3.frac (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6211846924163df : q11EdgeS004G002082F01AtanPositive.hi = N3.frac (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G002082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G002082F01AtanPositive_exact : atanP q11EdgeS004G002082F01AtanMagnitude = q11EdgeS004G002082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G002082F01AtanMagnitude q11EdgeS004G002082F01AtanReduced q11EdgeS004G002082F01AtanShifted q11EdgeS004G002082F01AtanPositive
    q11EdgeS004G002082F01AtanReduced_exact q11EdgeS004G002082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01AtanMagnitude = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (1 : Int) * 122218864070000000000 < (800504052746429914261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678285188676429914260 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G002082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G002082F01AtanShifted.lo = N3.frac (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab88febc0c0db41b
  have hBridge24 : q11EdgeS004G002082F01AtanShifted.hi = N3.frac (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2de8e1557152ebc8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (248219390948352312905694784748279016798644237672738737440697971107982222101687470284882856969249708950943041251445877454213727757540812954595373856007457843712850558053267837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F01AtanShifted.hi) = N3.frac (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (248219390946851374816971118214624190723838377824223888564782742227492631980445411398368656911948180367222247613292772710479603467544345947935877387428460894512036023713646211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F01AtanShifted.lo) = N3.frac (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G002082F01AtanPositive.lo = N3.frac (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01565f5fe2b2a10
  have hBridge46 : q11EdgeS004G002082F01AtanPositive.hi = N3.frac (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6211846924163df
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G002082F01AtanShifted.hi) = q11EdgeS004G002082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G002082F01AtanShifted.lo) = q11EdgeS004G002082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G002082F01AtanValue_exact : atanI q11EdgeS004G002082F01AtanArgument = q11EdgeS004G002082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G002082F01AtanArgument q11EdgeS004G002082F01AtanMagnitude q11EdgeS004G002082F01AtanPositive q11EdgeS004G002082F01AtanValue
    q11EdgeS004G002082F01AtanMagnitude_exact q11EdgeS004G002082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01AtanArgument = N3.frac (800504052746429914261) (122218864070000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (122218864070000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122218864069999999999 rfl
  have hInt7 : (0 : Int) * 122218864070000000000 ≤ (800504052746429914261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800504052746429914261 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G002082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G002082F01AtanPositive.lo = N3.frac (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f01565f5fe2b2a10
  have hBridge10 : q11EdgeS004G002082F01AtanPositive.hi = N3.frac (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6211846924163df
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1560524698717 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 983973489663989664957396505177223357847475727312671257520769704453281012212823194394851933369882659289749385005439350368366666601679553416920353294653623830328577462766665728 rfl
  have hInt13 : (2325266495547258457091301729458987478415737186097475324546833398522308572807723824449406692775182218992021050526093355258033962849096086535082823030505313727785473856629622403 : Int) * 1099511627776 < ((1560524698717 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 654358509588029340984204938084990017836953616731882669615617625278833952887716420324224747839232371364269400400404465171746570299536085806270574763829064169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G002082F01AtanPositive.lo) = N3.frac (1560524698717) 1099511627776 := root129_rdn_cert (1560524698717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1560524698719 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 995940380542352976365107524329667779774264328389448109399534876218784064706056575722210135679328790000025430705071532568477973518388057172645586474691554179257458715938258943 rfl
  have hInt17 : (2325266495548759395188217055988902399520251053162301240301170774123020932564647819984581467657986445649337227570292035155038181066121772619442885683590388873102243031261657469 : Int) * 1099511627776 ≤ (1560524698719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 642391618709666029576493918932545595910165015655105817736852453513330900394483038996866545529786240653993354700772282971635263382827582050545341583791133820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G002082F01AtanPositive.hi) = N3.frac (1560524698719) 1099511627776 := root129_rup_cert (1560524698719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G002082F01AtanValue.lo = N3.frac (1560524698717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G002082F01AtanValue.hi = N3.frac (1560524698719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1560524698717 : Int) * 1099511627776 = (1560524698717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G002082F01AtanPositive.lo) = q11EdgeS004G002082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1560524698719 : Int) * 1099511627776 = (1560524698719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G002082F01AtanPositive.hi) = q11EdgeS004G002082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G002082F01 : EV := ⟨⟨((561137052627 : Rat) / 274877906944), ((1122274105257 : Rat) / 549755813888)⟩, ⟨((45686635901 : Rat) / 34359738368), ((1461972348833 : Rat) / 1099511627776)⟩, ⟨((1560524698717 : Rat) / 1099511627776), ((1560524698719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G002082F01AtU_exact : edge q11EdgeS004G002082F01U q11EdgeS004G002082Y = q11EdgeS004G002082F01 := by
  refine q11Edge082_exact q11EdgeS004G002082F01U q11EdgeS004G002082Y q11EdgeS004G002082F01LogArgument q11EdgeS004G002082F01AtanArgument q11EdgeS004G002082F01LogValue q11EdgeS004G002082F01AtanValue q11EdgeS004G002082F01
    q11EdgeS004G002082F01LogArgument_exact q11EdgeS004G002082F01AtanArgument_exact q11EdgeS004G002082F01LogValue_exact q11EdgeS004G002082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G002082F01U = N3.frac (800504052746429914261) (214242149019432445000) := rfl
  have hBridge5 : q11EdgeS004G002082Y = N3.frac (24443772814000000) (42848429803886489) := rfl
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
  have hInt17 : 0 < (214242149019432445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214242149019432444999 rfl
  have hInt18 : (0 : Int) * 214242149019432445000 ≤ (800504052746429914261 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800504052746429914261 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G002082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42848429803886489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42848429803886488 rfl
  have hInt22 : (0 : Int) * 42848429803886489 ≤ (24443772814000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443772814000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G002082F01LogValue.lo = N3.frac (45686635901) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G002082F01LogValue.hi = N3.frac (1461972348833) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (45686635901 : Int) * (34359738368 : Int) = (45686635901 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) = N3.frac (45686635901) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1461972348833 : Int) * (1099511627776 : Int) = (1461972348833 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) = N3.frac (1461972348833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G002082F01AtanValue.lo = N3.frac (1560524698717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G002082F01AtanValue.hi = N3.frac (1560524698719) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((45686635901 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (11326897533 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) - (1 : Rat)) = N3.frac (11326897533) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7361304187705766558050549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800504052746429914261 : Int) * (11326897533 : Int) * (7361304187705766558050549760000 : Int) = (9067227380210038870400322418113 : Int) * 214242149019432445000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) - (1 : Rat))) = N3.frac (9067227380210038870400322418113) (7361304187705766558050549760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24443772814000000 : Int) * (1560524698717 : Int) * (368065209385288327902527488 : Int) = (298008681297454259997171875 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.lo) = N3.frac (298008681297454259997171875) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7361304187705766558050549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7361304187705766558050549760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((9067227380210038870400322418113 : Int) * 368065209385288327902527488 + (298008681297454259997171875 : Int) * 7361304187705766558050549760000) * (7361304187705766558050549760000 : Int) = (15027401006159124070343759918113 : Int) * 7361304187705766558050549760000 * 368065209385288327902527488 := rfl
  have hBridge57 : ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.lo)) = N3.frac (15027401006159124070343759918113) (7361304187705766558050549760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1461972348833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (362460721057 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) - (1 : Rat)) = N3.frac (362460721057) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (214242149019432445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800504052746429914261 : Int) * (362460721057 : Int) * (235561734006584529857617592320000 : Int) = (290151276167521747905556747293877 : Int) * 214242149019432445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) - (1 : Rat))) = N3.frac (290151276167521747905556747293877) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42848429803886489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (24443772814000000 : Int) * (1560524698719 : Int) * (368065209385288327902527488 : Int) = (298008681297836193947390625 : Int) * 42848429803886489 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.hi) = N3.frac (298008681297836193947390625) (368065209385288327902527488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (368065209385288327902527488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (235561734006584529857617592320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((290151276167521747905556747293877 : Int) * 368065209385288327902527488 + (298008681297836193947390625 : Int) * 235561734006584529857617592320000) * (235561734006584529857617592320000 : Int) = (480876832198136912031886747293877 : Int) * 235561734006584529857617592320000 * 368065209385288327902527488 := rfl
  have hBridge77 : ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.hi)) = N3.frac (480876832198136912031886747293877) (235561734006584529857617592320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7361304187705766558050549760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2244548210508 : Int) * 7361304187705766558050549760000 ≤ (15027401006159124070343759918113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4693846353258230634960218226688 rfl
  have hInt80 : (15027401006159124070343759918113 : Int) * 1099511627776 < ((2244548210508 : Int)+1) * 7361304187705766558050549760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2667457834447535923090331533311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.lo))) = N3.frac (2244548210508) 1099511627776 := root129_rdn_cert (2244548210508 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (235561734006584529857617592320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2244548210514 : Int)-1) * 235561734006584529857617592320000 < (480876832198136912031886747293877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121320051704931610249091247767551 rfl
  have hInt84 : (480876832198136912031886747293877 : Int) * 1099511627776 ≤ (2244548210514 : Int) * 235561734006584529857617592320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114241682301652919608526344552448 rfl
  have hBridge85 : (rup ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.hi))) = N3.frac (2244548210514) 1099511627776 := root129_rup_cert (2244548210514 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G002082F01.g.lo = N3.frac (561137052627) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2244548210508 : Int) * 274877906944 = (561137052627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.lo))) = q11EdgeS004G002082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G002082F01.g.hi = N3.frac (1122274105257) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2244548210514 : Int) * 549755813888 = (1122274105257 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G002082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G002082Y * q11EdgeS004G002082F01AtanValue.hi))) = q11EdgeS004G002082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G002082F01.l.lo = N3.frac (45686635901) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (45686635901 : Int) * 34359738368 = (45686635901 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.lo) = q11EdgeS004G002082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G002082F01.l.hi = N3.frac (1461972348833) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1461972348833 : Int) * 1099511627776 = (1461972348833 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G002082F01LogValue.hi) = q11EdgeS004G002082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G002082F01.a.lo = N3.frac (1560524698717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1560524698717 : Int) * 1099511627776 = (1560524698717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G002082F01AtanValue.lo = q11EdgeS004G002082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G002082F01.a.hi = N3.frac (1560524698719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1560524698719 : Int) * 1099511627776 = (1560524698719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G002082F01AtanValue.hi = q11EdgeS004G002082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G002082F01_exact : edge (q11EdgeS004G002082X + frequencyEdge 1) q11EdgeS004G002082Y = q11EdgeS004G002082F01 := by
  rw [q11EdgeS004G002082F01U_exact]
  exact q11EdgeS004G002082F01AtU_exact

end Li2Lean.P0.Q11Data
end
