/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G000.Coordinates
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
def q11EdgeS004G000082F03U : Rat := ((1224418074212197330581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082F03LogArgument : Rat := ((1512706120844166905933786349093702197797561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082F03AtanArgument : Rat := ((1224418074212197330581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082F03U_exact : q11EdgeS004G000082X + frequencyEdge 3 = q11EdgeS004G000082F03U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 2 + (7 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (1224418074212197330581 : Int) * 212877805902500845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G000082X + frequencyEdge 3) = N3.frac (1224418074212197330581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082F03U = N3.frac (1224418074212197330581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1224418074212197330581 : Int) * 212877805902500845000 = (1224418074212197330581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X + frequencyEdge 3) = q11EdgeS004G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082F03LogArgument_exact : q11EdgeS004G000082F03U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082F03LogArgument := by
  have hBridge1 : q11EdgeS004G000082F03U = N3.frac (1224418074212197330581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1224418074212197330581 : Int) * (1224418074212197330581 : Int) * (45316960245862823602998225225714025000000 : Int) = (1499199620457505969680886349093702197797561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082F03U * q11EdgeS004G000082F03U) = N3.frac (1499199620457505969680886349093702197797561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03U ^ 2) = (q11EdgeS004G000082F03U * q11EdgeS004G000082F03U) := pow_two q11EdgeS004G000082F03U
  have hBridge8 : (q11EdgeS004G000082F03U ^ 2) = N3.frac (1499199620457505969680886349093702197797561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt10 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23243494046000000 : Int) * (23243494046000000 : Int) * (1812678409834512944119929009028561 : Int) = (540260015466437450116000000000000 : Int) * 42575561180500169 * 42575561180500169 := rfl
  have hBridge14 : (q11EdgeS004G000082Y * q11EdgeS004G000082Y) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G000082Y ^ 2) = (q11EdgeS004G000082Y * q11EdgeS004G000082Y) := pow_two q11EdgeS004G000082Y
  have hBridge16 : (q11EdgeS004G000082Y ^ 2) = N3.frac (540260015466437450116000000000000) (1812678409834512944119929009028561) := hBridge15.trans hBridge14
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1812678409834512944119929009028561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1499199620457505969680886349093702197797561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082F03U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082F03LogArgument = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 = (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082F03U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082F03AtanArgument_exact : q11EdgeS004G000082F03U / q11EdgeS004G000082Y = q11EdgeS004G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G000082F03U = N3.frac (1224418074212197330581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1224418074212197330581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (1224418074212197330581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082F03U / q11EdgeS004G000082Y) = N3.frac (1224418074212197330581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082F03AtanArgument = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1224418074212197330581 : Int) * 116217470230000000000 = (1224418074212197330581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082F03U / q11EdgeS004G000082Y) = q11EdgeS004G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082F03LogK : Int := 5
def q11EdgeS004G000082F03LogDown : Rat := ((573473885471 : Rat) / 549755813888)
def q11EdgeS004G000082F03LogUp : Rat := ((1146947770943 : Rat) / 1099511627776)
def q11EdgeS004G000082F03LogY : Rat := ((23718071583 : Rat) / 1123229699359)
theorem q11EdgeS004G000082F03LogK_exact : logRed q11EdgeS004G000082F03LogArgument = q11EdgeS004G000082F03LogK := by
  have hBridge1 : q11EdgeS004G000082F03LogArgument = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18193045720246071776048081484205822699959 : Int) * 1512706120844166905933786349093702197797561 + (607294299275655662225407470479649182777053 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082F03LogArgument.num = (1512706120844166905933786349093702197797561 : Int) ∧ q11EdgeS004G000082F03LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (-18193045720246071776048081484205822699959) (607294299275655662225407470479649182777053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1512706120844166905933786349093702197797561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1512706120844166905933786349093702197797561 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1512706120844166905933786349093702197797561 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1512706120844166905933786349093702197797561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082F03LogArgument / pow2z (5 : Int)) = N3.frac (1512706120844166905933786349093702197797561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1450142727867610355295943207222848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450142727867610355295943207222848799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1512706120844166905933786349093702197797561 : Int) * 3 ≤ (4 : Int) * 1450142727867610355295943207222848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1262452548937940703382413781610288606607317 rfl
  have hBridge42 : (q11EdgeS004G000082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1450142727867610355295943207222848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1450142727867610355295943207222848799999999 rfl
  have hInt45 : (2 : Int) * 1450142727867610355295943207222848800000000 ≤ (1512706120844166905933786349093702197797561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1637832906797280007209472632835408993392683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G000082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1512706120844166905933786349093702197797561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G000082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G000082F03LogDown_exact : rdn (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK) = q11EdgeS004G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogArgument = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1512706120844166905933786349093702197797561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK) = N3.frac (1512706120844166905933786349093702197797561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1450142727867610355295943207222848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1146947770942 : Int) * 1450142727867610355295943207222848800000000 ≤ (1512706120844166905933786349093702197797561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581516091008195707351860439485447632654336 rfl
  have hInt18 : (1512706120844166905933786349093702197797561 : Int) * 1099511627776 < ((1146947770942 : Int)+1) * 1450142727867610355295943207222848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868626636859414647944082767737401167345663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK)) = N3.frac (1146947770942) 1099511627776 := root129_rdn_cert (1146947770942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F03LogDown = N3.frac (573473885471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1146947770942 : Int) * 549755813888 = (573473885471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK)) = q11EdgeS004G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F03LogUp_exact : rup (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK) = q11EdgeS004G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogArgument = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1512706120844166905933786349093702197797561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (1512706120844166905933786349093702197797561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK) = N3.frac (1512706120844166905933786349093702197797561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1450142727867610355295943207222848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1146947770943 : Int)-1) * 1450142727867610355295943207222848800000000 < (1512706120844166905933786349093702197797561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581516091008195707351860439485447632654335 rfl
  have hInt18 : (1512706120844166905933786349093702197797561 : Int) * 1099511627776 ≤ (1146947770943 : Int) * 1450142727867610355295943207222848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 868626636859414647944082767737401167345664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK)) = N3.frac (1146947770943) 1099511627776 := root129_rup_cert (1146947770943 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F03LogUp = N3.frac (1146947770943) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1146947770943 : Int) * 1099511627776 = (1146947770943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082F03LogArgument / pow2z q11EdgeS004G000082F03LogK)) = q11EdgeS004G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F03LogY_exact : logCoordinate q11EdgeS004G000082F03LogDown = q11EdgeS004G000082F03LogY := by
  have hBridge1 : q11EdgeS004G000082F03LogDown = N3.frac (573473885471) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((573473885471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (23718071583 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082F03LogDown - (1 : Rat)) = N3.frac (23718071583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((573473885471 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1123229699359 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082F03LogDown + (1 : Rat)) = N3.frac (1123229699359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23718071583 : Int) * 549755813888 * (1123229699359 : Int) = (23718071583 : Int) * 549755813888 * (1123229699359 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082F03LogDown - (1 : Rat)) / (q11EdgeS004G000082F03LogDown + (1 : Rat))) = N3.frac (23718071583) (1123229699359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082F03LogDown = ((q11EdgeS004G000082F03LogDown - (1 : Rat)) / (q11EdgeS004G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082F03LogDown = N3.frac (23718071583) (1123229699359) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt23 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23718071583 : Int) * 1123229699359 = (23718071583 : Int) * 1123229699359 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082F03LogDown = q11EdgeS004G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082F03LogH0 : Rat := ((1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012 : Rat) / 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385)
def q11EdgeS004G000082F03LogH1 : Rat := ((975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929 : Rat) / 2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755)
def q11EdgeS004G000082F03LogH2 : Rat := ((154682270298524985352026701593233902749685741138452135395472269484648488032 : Rat) / 773165022007690935670585659984849272325263806093899993027738042204796718785)
def q11EdgeS004G000082F03LogH3 : Rat := ((17515302375275741825579308764670986141994101024695 : Rat) / 122564595910754347175663154521921776481203966504397)
def q11EdgeS004G000082F03LogH4 : Rat := ((13883157455019751584252692 : Rat) / 124902850794688842976077219)
def q11EdgeS004G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F03LogP1 : Rat := ((562546919616312125889 : Rat) / 1261644957522109525010881)
def q11EdgeS004G000082F03LogP2 : Rat := ((316459036769801536502234808499818584040321 : Rat) / 1591747998840965547735885123661321772483168396161)
def q11EdgeS004G000082F03LogP3 : Rat := ((178023056319597108309179832614438924536803148721719042403970369 : Rat) / 2008220836383612819923599116843764343701983911932207774098020888843627841)
def q11EdgeS004G000082F03LogP4 : Rat := ((100146321953270600898226484288195940844462143881129828896575580338807426252553783041 : Rat) / 2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921)
def q11EdgeS004G000082F03LogP5 : Rat := ((56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449 : Rat) / 3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401)
def q11EdgeS004G000082F03LogP6 : Rat := ((31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161 : Rat) / 4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281)
theorem q11EdgeS004G000082F03LogH6_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 6 0 = q11EdgeS004G000082F03LogH6 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082F03LogH5_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 5 1 = q11EdgeS004G000082F03LogH5 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1261644957522109525010881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH6)) = q11EdgeS004G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 5 0 q11EdgeS004G000082F03LogH6 q11EdgeS004G000082F03LogH5 q11EdgeS004G000082F03LogH6_exact hBridge32
theorem q11EdgeS004G000082F03LogH4_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 4 2 = q11EdgeS004G000082F03LogH4 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH4 = N3.frac (13883157455019751584252692) (124902850794688842976077219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13878094532743204775119691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (1 : Int) * (13878094532743204775119691 : Int) = (562546919616312125889 : Int) * 1261644957522109525010881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH5) = N3.frac (562546919616312125889) (13878094532743204775119691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13878094532743204775119691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (124902850794688842976077219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13878094532743204775119691 + (562546919616312125889 : Int) * 9) * (124902850794688842976077219 : Int) = (13883157455019751584252692 : Int) * 9 * 13878094532743204775119691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH5)) = N3.frac (13883157455019751584252692) (124902850794688842976077219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (124902850794688842976077219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (124902850794688842976077219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13883157455019751584252692 : Int) * 124902850794688842976077219 = (13883157455019751584252692 : Int) * 124902850794688842976077219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH5)) = q11EdgeS004G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 4 1 q11EdgeS004G000082F03LogH5 q11EdgeS004G000082F03LogH4 q11EdgeS004G000082F03LogH5_exact hBridge32
theorem q11EdgeS004G000082F03LogH3_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 3 3 = q11EdgeS004G000082F03LogH3 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH3 = N3.frac (17515302375275741825579308764670986141994101024695) (122564595910754347175663154521921776481203966504397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH4 = N3.frac (13883157455019751584252692) (124902850794688842976077219) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (124902850794688842976077219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17509227987250621025094736360274539497314852357771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (13883157455019751584252692 : Int) * (17509227987250621025094736360274539497314852357771 : Int) = (867769717874400069224629199492377811321238132 : Int) * 1261644957522109525010881 * 124902850794688842976077219 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH4) = N3.frac (867769717874400069224629199492377811321238132) (17509227987250621025094736360274539497314852357771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17509227987250621025094736360274539497314852357771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122564595910754347175663154521921776481203966504397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17509227987250621025094736360274539497314852357771 + (867769717874400069224629199492377811321238132 : Int) * 7) * (122564595910754347175663154521921776481203966504397 : Int) = (17515302375275741825579308764670986141994101024695 : Int) * 7 * 17509227987250621025094736360274539497314852357771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH4)) = N3.frac (17515302375275741825579308764670986141994101024695) (122564595910754347175663154521921776481203966504397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122564595910754347175663154521921776481203966504397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122564595910754347175663154521921776481203966504397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17515302375275741825579308764670986141994101024695 : Int) * 122564595910754347175663154521921776481203966504397 = (17515302375275741825579308764670986141994101024695 : Int) * 122564595910754347175663154521921776481203966504397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH4)) = q11EdgeS004G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 3 2 q11EdgeS004G000082F03LogH4 q11EdgeS004G000082F03LogH3 q11EdgeS004G000082F03LogH4_exact hBridge32
theorem q11EdgeS004G000082F03LogH2_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 2 4 = q11EdgeS004G000082F03LogH2 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH2 = N3.frac (154682270298524985352026701593233902749685741138452135395472269484648488032) (773165022007690935670585659984849272325263806093899993027738042204796718785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH3 = N3.frac (17515302375275741825579308764670986141994101024695) (122564595910754347175663154521921776481203966504397) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122564595910754347175663154521921776481203966504397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154633004401538187134117131996969854465052761218779998605547608440959343757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (17515302375275741825579308764670986141994101024695 : Int) * (154633004401538187134117131996969854465052761218779998605547608440959343757 : Int) = (9853179397359643581913919252809656926595983934427357984932208737828855 : Int) * 1261644957522109525010881 * 122564595910754347175663154521921776481203966504397 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH3) = N3.frac (9853179397359643581913919252809656926595983934427357984932208737828855) (154633004401538187134117131996969854465052761218779998605547608440959343757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154633004401538187134117131996969854465052761218779998605547608440959343757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (773165022007690935670585659984849272325263806093899993027738042204796718785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154633004401538187134117131996969854465052761218779998605547608440959343757 + (9853179397359643581913919252809656926595983934427357984932208737828855 : Int) * 5) * (773165022007690935670585659984849272325263806093899993027738042204796718785 : Int) = (154682270298524985352026701593233902749685741138452135395472269484648488032 : Int) * 5 * 154633004401538187134117131996969854465052761218779998605547608440959343757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH3)) = N3.frac (154682270298524985352026701593233902749685741138452135395472269484648488032) (773165022007690935670585659984849272325263806093899993027738042204796718785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (773165022007690935670585659984849272325263806093899993027738042204796718785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (773165022007690935670585659984849272325263806093899993027738042204796718785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154682270298524985352026701593233902749685741138452135395472269484648488032 : Int) * 773165022007690935670585659984849272325263806093899993027738042204796718785 = (154682270298524985352026701593233902749685741138452135395472269484648488032 : Int) * 773165022007690935670585659984849272325263806093899993027738042204796718785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH3)) = q11EdgeS004G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 2 3 q11EdgeS004G000082F03LogH3 q11EdgeS004G000082F03LogH2 q11EdgeS004G000082F03LogH3_exact hBridge32
theorem q11EdgeS004G000082F03LogH1_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 1 5 = q11EdgeS004G000082F03LogH1 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH1 = N3.frac (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929) (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH2 = N3.frac (154682270298524985352026701593233902749685741138452135395472269484648488032) (773165022007690935670585659984849272325263806093899993027738042204796718785) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (773165022007690935670585659984849272325263806093899993027738042204796718785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (154682270298524985352026701593233902749685741138452135395472269484648488032 : Int) * (975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585 : Int) = (87016034675692999599323607770296284731799951837754902943403750396981902891641185516891493860448 : Int) * 1261644957522109525010881 * 773165022007690935670585659984849272325263806093899993027738042204796718785 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH2) = N3.frac (87016034675692999599323607770296284731799951837754902943403750396981902891641185516891493860448) (975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585 + (87016034675692999599323607770296284731799951837754902943403750396981902891641185516891493860448 : Int) * 3) * (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 : Int) = (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929 : Int) * 3 * 975459751348474106598868680530642501311821547989629070897330288296058288329353602448625320222099585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH2)) = N3.frac (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929) (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929 : Int) * 2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 = (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929 : Int) * 2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH2)) = q11EdgeS004G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 1 4 q11EdgeS004G000082F03LogH2 q11EdgeS004G000082F03LogH1 q11EdgeS004G000082F03LogH2_exact hBridge32
theorem q11EdgeS004G000082F03LogH0_exact : hsum (q11EdgeS004G000082F03LogY ^ 2) 0 6 = q11EdgeS004G000082F03LogH0 := by
  have hBridge1 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt2 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge6 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge8 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F03LogH0 = N3.frac (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012) (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F03LogH1 = N3.frac (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929) (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755) := rfl
  have hInt19 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (562546919616312125889 : Int) * (975720799452501185597666651353953390166016947845142335606160499547249234038028526005175994703680929 : Int) * (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) = (182962910045856662995500060427401513680470842203301693927250832286344476151368757856809131535330387493807849655178823627 : Int) * 1261644957522109525010881 * 2926379254045422319796606041591927503935464643968887212691990864888174864988060807345875960666298755 := rfl
  have hBridge23 : ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH1) = N3.frac (182962910045856662995500060427401513680470842203301693927250832286344476151368757856809131535330387493807849655178823627) (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 + (182962910045856662995500060427401513680470842203301693927250832286344476151368757856809131535330387493807849655178823627 : Int) * 1) * (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) = (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012 : Int) * 1 * 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH1)) = N3.frac (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012) (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012 : Int) * 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 = (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012 : Int) * 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F03LogY ^ 2) * q11EdgeS004G000082F03LogH1)) = q11EdgeS004G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 0 5 q11EdgeS004G000082F03LogH1 q11EdgeS004G000082F03LogH0 q11EdgeS004G000082F03LogH1_exact hBridge32
theorem q11EdgeS004G000082F03LogP0_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F03LogP0 := by
  have hBridge1 : q11EdgeS004G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082F03LogP1_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F03LogP1 := by
  have hBridge1 : q11EdgeS004G000082F03LogP1 = N3.frac (562546919616312125889) (1261644957522109525010881) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (562546919616312125889 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP0 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562546919616312125889 : Int) * 1261644957522109525010881 = (562546919616312125889 : Int) * 1261644957522109525010881 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP0 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 0 q11EdgeS004G000082F03LogP0 q11EdgeS004G000082F03LogP1 q11EdgeS004G000082F03LogP0_exact hBridge19
theorem q11EdgeS004G000082F03LogP2_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F03LogP2 := by
  have hBridge1 : q11EdgeS004G000082F03LogP2 = N3.frac (316459036769801536502234808499818584040321) (1591747998840965547735885123661321772483168396161) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP1 = N3.frac (562546919616312125889) (1261644957522109525010881) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591747998840965547735885123661321772483168396161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562546919616312125889 : Int) * (562546919616312125889 : Int) * (1591747998840965547735885123661321772483168396161 : Int) = (316459036769801536502234808499818584040321 : Int) * 1261644957522109525010881 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP1 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (316459036769801536502234808499818584040321) (1591747998840965547735885123661321772483168396161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591747998840965547735885123661321772483168396161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591747998840965547735885123661321772483168396161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316459036769801536502234808499818584040321 : Int) * 1591747998840965547735885123661321772483168396161 = (316459036769801536502234808499818584040321 : Int) * 1591747998840965547735885123661321772483168396161 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP1 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 1 q11EdgeS004G000082F03LogP1 q11EdgeS004G000082F03LogP2 q11EdgeS004G000082F03LogP1_exact hBridge19
theorem q11EdgeS004G000082F03LogP3_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F03LogP3 := by
  have hBridge1 : q11EdgeS004G000082F03LogP3 = N3.frac (178023056319597108309179832614438924536803148721719042403970369) (2008220836383612819923599116843764343701983911932207774098020888843627841) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP2 = N3.frac (316459036769801536502234808499818584040321) (1591747998840965547735885123661321772483168396161) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (1591747998840965547735885123661321772483168396161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2008220836383612819923599116843764343701983911932207774098020888843627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316459036769801536502234808499818584040321 : Int) * (562546919616312125889 : Int) * (2008220836383612819923599116843764343701983911932207774098020888843627841 : Int) = (178023056319597108309179832614438924536803148721719042403970369 : Int) * 1591747998840965547735885123661321772483168396161 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP2 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (178023056319597108309179832614438924536803148721719042403970369) (2008220836383612819923599116843764343701983911932207774098020888843627841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2008220836383612819923599116843764343701983911932207774098020888843627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2008220836383612819923599116843764343701983911932207774098020888843627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178023056319597108309179832614438924536803148721719042403970369 : Int) * 2008220836383612819923599116843764343701983911932207774098020888843627841 = (178023056319597108309179832614438924536803148721719042403970369 : Int) * 2008220836383612819923599116843764343701983911932207774098020888843627841 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP2 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 2 q11EdgeS004G000082F03LogP2 q11EdgeS004G000082F03LogP3 q11EdgeS004G000082F03LogP2_exact hBridge19
theorem q11EdgeS004G000082F03LogP4_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F03LogP4 := by
  have hBridge1 : q11EdgeS004G000082F03LogP4 = N3.frac (100146321953270600898226484288195940844462143881129828896575580338807426252553783041) (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP3 = N3.frac (178023056319597108309179832614438924536803148721719042403970369) (2008220836383612819923599116843764343701983911932207774098020888843627841) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (2008220836383612819923599116843764343701983911932207774098020888843627841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178023056319597108309179832614438924536803148721719042403970369 : Int) * (562546919616312125889 : Int) * (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 : Int) = (100146321953270600898226484288195940844462143881129828896575580338807426252553783041 : Int) * 2008220836383612819923599116843764343701983911932207774098020888843627841 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP3 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (100146321953270600898226484288195940844462143881129828896575580338807426252553783041) (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100146321953270600898226484288195940844462143881129828896575580338807426252553783041 : Int) * 2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 = (100146321953270600898226484288195940844462143881129828896575580338807426252553783041 : Int) * 2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP3 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 3 q11EdgeS004G000082F03LogP3 q11EdgeS004G000082F03LogP4 q11EdgeS004G000082F03LogP3_exact hBridge19
theorem q11EdgeS004G000082F03LogP5_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F03LogP5 := by
  have hBridge1 : q11EdgeS004G000082F03LogP5 = N3.frac (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449) (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP4 = N3.frac (100146321953270600898226484288195940844462143881129828896575580338807426252553783041) (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100146321953270600898226484288195940844462143881129828896575580338807426252553783041 : Int) * (562546919616312125889 : Int) * (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 : Int) = (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449 : Int) * 2533661691814218458698360209170500003407328696076958625707351398171579969686632733632793039537921 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP4 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449) (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449 : Int) * 3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 = (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449 : Int) * 3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP4 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 4 q11EdgeS004G000082F03LogP4 q11EdgeS004G000082F03LogP5 q11EdgeS004G000082F03LogP4_exact hBridge19
theorem q11EdgeS004G000082F03LogP6_exact : (q11EdgeS004G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F03LogP6 := by
  have hBridge1 : q11EdgeS004G000082F03LogP6 = N3.frac (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161) (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281) := rfl
  have hBridge2 : q11EdgeS004G000082F03LogP5 = N3.frac (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449) (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401) := rfl
  have hBridge3 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hInt4 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge8 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge10 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge9.trans hBridge8
  have hInt11 : (3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56337004925715831091560376256596972051818934502895237272927480528692412803468162292201011320307985248449 : Int) * (562546919616312125889 : Int) * (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 : Int) = (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161 : Int) * 3196581497544345801764485702655289960605346324474363511586015824384804303791124235735044805214348988985505573860737118401 * 1261644957522109525010881 := rfl
  have hBridge15 : (q11EdgeS004G000082F03LogP5 * (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161) (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161 : Int) * 4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 = (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161 : Int) * 4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 := rfl
  have hBridge19 : (q11EdgeS004G000082F03LogP5 * (q11EdgeS004G000082F03LogY ^ 2)) = q11EdgeS004G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03LogY ^ 2) 5 q11EdgeS004G000082F03LogP5 q11EdgeS004G000082F03LogP6 q11EdgeS004G000082F03LogP5_exact hBridge19
def q11EdgeS004G000082F03LogPositive : QI := ⟨((482132288847 : Rat) / 137438953472), ((1928529155389 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082F03LogPositive_exact : logPos q11EdgeS004G000082F03LogArgument q11EdgeS004G000082F03LogK = q11EdgeS004G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082F03LogArgument q11EdgeS004G000082F03LogK q11EdgeS004G000082F03LogDown q11EdgeS004G000082F03LogUp q11EdgeS004G000082F03LogY q11EdgeS004G000082F03LogH0 q11EdgeS004G000082F03LogP6 q11EdgeS004G000082F03LogPositive
    q11EdgeS004G000082F03LogDown_exact q11EdgeS004G000082F03LogUp_exact q11EdgeS004G000082F03LogY_exact q11EdgeS004G000082F03LogH0_exact q11EdgeS004G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03LogDown = N3.frac (573473885471) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G000082F03LogUp = N3.frac (1146947770943) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F03LogY = N3.frac (23718071583) (1123229699359) := rfl
  have hBridge7 : q11EdgeS004G000082F03LogH0 = N3.frac (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012) (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385) := rfl
  have hBridge8 : q11EdgeS004G000082F03LogP6 = N3.frac (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161) (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (573473885471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573473885470 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1123229699359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123229699358 rfl
  have hInt15 : (0 : Int) * 1123229699359 ≤ (23718071583 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23718071583 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G000082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23718071583 : Int) * (1230866839464618990342322495582714036346738805764833253654543343220436001435734199515849059139059691146913453786038969408012 : Int) * (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) = (29193787807562802608760390624702012811490814803734248174237255367678438830523034518278111927683418105932364666403034642446775749722996 : Int) * 1123229699359 * 1230683876554573133679326995522286634833058334922629951960616092388149656959582830757992250007524360759419645936383790584385 := rfl
  have hBridge21 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0) = N3.frac (29193787807562802608760390624702012811490814803734248174237255367678438830523034518278111927683418105932364666403034642446775749722996) (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (29193787807562802608760390624702012811490814803734248174237255367678438830523034518278111927683418105932364666403034642446775749722996 : Int) * (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) = (58387575615125605217520781249404025622981629607468496348474510735356877661046069036556223855366836211864729332806069284893551499445992 : Int) * 1 * 1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) = N3.frac (58387575615125605217520781249404025622981629607468496348474510735356877661046069036556223855366836211864729332806069284893551499445992) (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4529930258033556761847208601764340924096029898861002537387613428392955591753818047083504924285229589359093099183244793762447098519490820974994873740529758879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23718071583 : Int) * (31692208581370443922068684950771398949379849556403358100441531390979414352434241808359882101357851724347203585325055029996161 : Int) * (4529930258033556761847208601764340924096029898861002537387613428392955591753818047083504924285229589359093099183244793762447098519490820974994873740529758879 : Int) = (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 1123229699359 * 4032950927685297412001734144723427906922107906511084692170460517625398245391568903831069096232894197904825949705779884135766712944393550110321281 := rfl
  have hBridge31 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) = N3.frac (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863) (4529930258033556761847208601764340924096029898861002537387613428392955591753818047083504924285229589359093099183244793762447098519490820974994873740529758879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1123229699359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23718071583 : Int) * (23718071583 : Int) * (1261644957522109525010881 : Int) = (562546919616312125889 : Int) * 1123229699359 * 1123229699359 := rfl
  have hBridge36 : (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) = N3.frac (562546919616312125889) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G000082F03LogY ^ 2) = (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogY) := pow_two q11EdgeS004G000082F03LogY
  have hBridge38 : (q11EdgeS004G000082F03LogY ^ 2) = N3.frac (562546919616312125889) (1261644957522109525010881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1261644957522109525010881 - (562546919616312125889 : Int) * 1) * (1261644957522109525010881 : Int) = (1261082410602493212884992 : Int) * 1 * 1261644957522109525010881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2)) = N3.frac (1261082410602493212884992) (1261644957522109525010881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4529930258033556761847208601764340924096029898861002537387613428392955591753818047083504924285229589359093099183244793762447098519490820974994873740529758879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1261644957522109525010881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4527910435977010519917517701856100294426934620095722365073733152335642050625928656832195683890314547652261608908478058634989257658238212990753826812962275328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1261082410602493212884992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 1261644957522109525010881 * (4527910435977010519917517701856100294426934620095722365073733152335642050625928656832195683890314547652261608908478058634989257658238212990753826812962275328 : Int) = (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 4529930258033556761847208601764340924096029898861002537387613428392955591753818047083504924285229589359093099183244793762447098519490820974994873740529758879 * (1261082410602493212884992 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))) = N3.frac (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863) (4527910435977010519917517701856100294426934620095722365073733152335642050625928656832195683890314547652261608908478058634989257658238212990753826812962275328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4527910435977010519917517701856100294426934620095722365073733152335642050625928656832195683890314547652261608908478058634989257658238212990753826812962275328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * (2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 : Int) = (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 1 * 4527910435977010519917517701856100294426934620095722365073733152335642050625928656832195683890314547652261608908478058634989257658238212990753826812962275328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2)))) = N3.frac (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863) (2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G000082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1146947770943 : Int) * 549755813888 - (573473885471 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1146947770942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (573473885471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1146947770942 : Int) = (1 : Int) * 1099511627776 * (573473885471 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) / q11EdgeS004G000082F03LogDown) = N3.frac (1) (1146947770942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((58387575615125605217520781249404025622981629607468496348474510735356877661046069036556223855366836211864729332806069284893551499445992 : Int) * 2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 - (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215) * (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) = (36815772302978974352381663958779086978713307034857945643301173590429011069457546396329778430034419970130559600563338451583627079260310170025860618458926423777 : Int) * 1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 * 2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) = N3.frac (36815772302978974352381663958779086978713307034857945643301173590429011069457546396329778430034419970130559600563338451583627079260310170025860618458926423777) (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((36815772302978974352381663958779086978713307034857945643301173590429011069457546396329778430034419970130559600563338451583627079260310170025860618458926423777 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) * (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Int) = (58319665176557415223489274505185364602111187533862478062283306309806910214823430638301164508023984469483673267233813916837384536796523937283393106078241175407275696023981213 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogK : Rat) * L2.lo)) = N3.frac (58319665176557415223489274505185364602111187533862478062283306309806910214823430638301164508023984469483673267233813916837384536796523937283393106078241175407275696023981213) (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((58387575615125605217520781249404025622981629607468496348474510735356877661046069036556223855366836211864729332806069284893551499445992 : Int) * 2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 + (751678071756311069184112343105070871350442265236545643447855145437391310090452937511011051505445988697166958582613903524863158813192863 : Int) * 1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215) * (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) = (36815772302978974352960456074031446501985073539048850214241014134661151214912394858316569738804068732014038110222531862880445637368922875740005250745084928287 : Int) * 1382340680668361849699208978693950756027759930689654771466331426061558707521011205006357813062403553223671585832442591137739578469909215 * 2263955217988505259958758850928050147213467310047861182536866576167821025312964328416097841945157273826130804454239029317494628829119106495376913406481137664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) = N3.frac (36815772302978974352960456074031446501985073539048850214241014134661151214912394858316569738804068732014038110222531862880445637368922875740005250745084928287) (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1146947770942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((36815772302978974352960456074031446501985073539048850214241014134661151214912394858316569738804068732014038110222531862880445637368922875740005250745084928287 : Int) * 1146947770942 + (1 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) * (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) = (36815772303738924178931783250524524262056763688191084296858779762690366887236418759959676600673106591748707533358514561657379764054886513614320232954881106207 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 * 1146947770942 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) / q11EdgeS004G000082F03LogDown)) = N3.frac (36815772303738924178931783250524524262056763688191084296858779762690366887236418759959676600673106591748707533358514561657379764054886513614320232954881106207) (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((36815772303738924178931783250524524262056763688191084296858779762690366887236418759959676600673106591748707533358514561657379764054886513614320232954881106207 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640) * (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Int) = (58319665176571910116199163594509806700895902565321707249045992671960983712484302916948643634846763990544981866296535242944200914119083036004413552378595350258380443000976227 : Int) * 871622758925574525084122157607299306677184914368426555276693631824611094745491266440197669148885550423060359714882026287235432099210856000720111661495238000640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) / q11EdgeS004G000082F03LogDown)) + ((q11EdgeS004G000082F03LogK : Rat) * L2.hi)) = N3.frac (58319665176571910116199163594509806700895902565321707249045992671960983712484302916948643634846763990544981866296535242944200914119083036004413552378595350258380443000976227) (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3857058310776 : Int) * 16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 ≤ (58319665176557415223489274505185364602111187533862478062283306309806910214823430638301164508023984469483673267233813916837384536796523937283393106078241175407275696023981213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15497271555777586693907472768068569143224433266760844993608558474905660779163965723593794296415456311739233262826642892208644746143907777652445760517067488930954637672972288 rfl
  have hInt114 : (58319665176557415223489274505185364602111187533862478062283306309806910214823430638301164508023984469483673267233813916837384536796523937283393106078241175407275696023981213 : Int) * 1099511627776 < ((3857058310776 : Int)+1) * 16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127613219871951824695321070571630645387644720307837777629647088155311334359350973339907584018304339335373817916803959278237122203467252878867404413185311069045362327027711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogK : Rat) * L2.lo))) = N3.frac (3857058310776) 1099511627776 := root129_rdn_cert (3857058310776 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3857058310778 : Int)-1) * 16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 < (58319665176571910116199163594509806700895902565321707249045992671960983712484302916948643634846763990544981866296535242944200914119083036004413552378595350258380443000976227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14809689858016676510844275147272184982644486995382156092951546034092096185364671438557546694858788508783499370058195919784130118505203366601548391442317469487357705848881151 rfl
  have hInt118 : (58319665176571910116199163594509806700895902565321707249045992671960983712484302916948643634846763990544981866296535242944200914119083036004413552378595350258380443000976227 : Int) * 1099511627776 ≤ (3857058310778 : Int) * 16624884775649538518602793838640199788612077987068682771238205563060972113523316696933701880433760651074607080743446851486881868347375030531313164930252800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1815194917632862007758518691368014805967590991686526678286659528968875928158645258376155185574972142291107710685250931702751749842171663929764773487935330512642294151118848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) / q11EdgeS004G000082F03LogDown)) + ((q11EdgeS004G000082F03LogK : Rat) * L2.hi))) = N3.frac (3857058310778) 1099511627776 := root129_rup_cert (3857058310778 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G000082F03LogPositive.lo = N3.frac (482132288847) (137438953472) := rfl
  have hBridge121 : q11EdgeS004G000082F03LogPositive.hi = N3.frac (1928529155389) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3857058310776 : Int) * 137438953472 = (482132288847 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogK : Rat) * L2.lo))) = q11EdgeS004G000082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3857058310778 : Int) * 549755813888 = (1928529155389 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS004G000082F03LogY * q11EdgeS004G000082F03LogP6) / ((1 : Rat) - (q11EdgeS004G000082F03LogY ^ 2))))) + ((q11EdgeS004G000082F03LogUp - q11EdgeS004G000082F03LogDown) / q11EdgeS004G000082F03LogDown)) + ((q11EdgeS004G000082F03LogK : Rat) * L2.hi))) = q11EdgeS004G000082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G000082F03LogValue : QI := ⟨((482132288847 : Rat) / 137438953472), ((1928529155389 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082F03LogValue_exact : logI q11EdgeS004G000082F03LogArgument = q11EdgeS004G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082F03LogArgument q11EdgeS004G000082F03LogK q11EdgeS004G000082F03LogPositive q11EdgeS004G000082F03LogValue q11EdgeS004G000082F03LogK_exact q11EdgeS004G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03LogArgument = N3.frac (1512706120844166905933786349093702197797561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (1512706120844166905933786349093702197797561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1512706120844166905933786349093702197797560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F03LogPositive.lo = N3.frac (482132288847) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G000082F03LogPositive.hi = N3.frac (1928529155389) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G000082F03LogValue.lo = N3.frac (482132288847) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G000082F03LogValue.hi = N3.frac (1928529155389) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (482132288847 : Int) * 137438953472 = (482132288847 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G000082F03LogPositive.lo = q11EdgeS004G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928529155389 : Int) * 549755813888 = (1928529155389 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G000082F03LogPositive.hi = q11EdgeS004G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082F03AtanMagnitude : Rat := ((1224418074212197330581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082F03AtanReduced : Rat := ((116217470230000000000 : Rat) / 1224418074212197330581)
def q11EdgeS004G000082F03AtanRatio : Rat := ((116217470230000000000 : Rat) / 1224418074212197330581)
def q11EdgeS004G000082F03AtanDown : Rat := ((104361788313 : Rat) / 1099511627776)
def q11EdgeS004G000082F03AtanUp : Rat := ((52180894157 : Rat) / 549755813888)
def q11EdgeS004G000082F03AtanIndex : Nat := 0
theorem q11EdgeS004G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082F03AtanArgument = q11EdgeS004G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082F03AtanArgument = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (1224418074212197330581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224418074212197330581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082F03AtanMagnitude = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1224418074212197330581 : Int) * 116217470230000000000 = (1224418074212197330581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082F03AtanArgument = q11EdgeS004G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082F03AtanMagnitude = q11EdgeS004G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G000082F03AtanMagnitude = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (1224418074212197330581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108200603982197330580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (1224418074212197330581 : Int) = (116217470230000000000 : Int) * 1 * (1224418074212197330581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082F03AtanMagnitude) = N3.frac (116217470230000000000) (1224418074212197330581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082F03AtanReduced = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hInt14 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 1224418074212197330581 = (116217470230000000000 : Int) * 1224418074212197330581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082F03AtanMagnitude) = q11EdgeS004G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082F03AtanIndex_exact : atIdx q11EdgeS004G000082F03AtanReduced = q11EdgeS004G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G000082F03AtanReduced = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1224418074212197330581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1224418074212197330580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (116217470230000000000 : Int) * 8 < (1 : Int) * 1224418074212197330581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294678312372197330580 rfl
  have hBridge13 : q11EdgeS004G000082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G000082F03AtanIndex]
theorem q11EdgeS004G000082F03AtanRatio_exact : (q11EdgeS004G000082F03AtanReduced - (q11EdgeS004G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082F03AtanReduced * ((q11EdgeS004G000082F03AtanIndex : Rat) / 4)) = q11EdgeS004G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G000082F03AtanReduced = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G000082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G000082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G000082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 1 - (0 : Int) * 1224418074212197330581) * (1224418074212197330581 : Int) = (116217470230000000000 : Int) * 1224418074212197330581 * 1 := rfl
  have hBridge16 : (q11EdgeS004G000082F03AtanReduced - ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (116217470230000000000) (1224418074212197330581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1224418074212197330581 * 1 := rfl
  have hBridge22 : (q11EdgeS004G000082F03AtanReduced * ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082F03AtanReduced * ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (116217470230000000000 : Int) * 1 * (1224418074212197330581 : Int) = (116217470230000000000 : Int) * 1224418074212197330581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F03AtanReduced - ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F03AtanReduced * ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116217470230000000000) (1224418074212197330581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082F03AtanRatio = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hInt35 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1224418074212197330581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (116217470230000000000 : Int) * 1224418074212197330581 = (116217470230000000000 : Int) * 1224418074212197330581 := rfl
  have hBridge38 : ((q11EdgeS004G000082F03AtanReduced - ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F03AtanReduced * ((q11EdgeS004G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082F03AtanDown_exact : rdn q11EdgeS004G000082F03AtanRatio = q11EdgeS004G000082F03AtanDown := by
  have hBridge1 : q11EdgeS004G000082F03AtanRatio = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hInt2 : 0 < (1224418074212197330581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104361788313 : Int) * 1224418074212197330581 ≤ (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1051659051801996700147 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 < ((104361788313 : Int)+1) * 1224418074212197330581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172759022410200630433 rfl
  have hBridge5 : (rdn q11EdgeS004G000082F03AtanRatio) = N3.frac (104361788313) 1099511627776 := root129_rdn_cert (104361788313 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104361788313 : Int) * 1099511627776 = (104361788313 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082F03AtanRatio) = q11EdgeS004G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082F03AtanUp_exact : rup q11EdgeS004G000082F03AtanRatio = q11EdgeS004G000082F03AtanUp := by
  have hBridge1 : q11EdgeS004G000082F03AtanRatio = N3.frac (116217470230000000000) (1224418074212197330581) := rfl
  have hInt2 : 0 < (1224418074212197330581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104361788314 : Int)-1) * 1224418074212197330581 < (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1051659051801996700146 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 ≤ (104361788314 : Int) * 1224418074212197330581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172759022410200630434 rfl
  have hBridge5 : (rup q11EdgeS004G000082F03AtanRatio) = N3.frac (104361788314) 1099511627776 := root129_rup_cert (104361788314 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F03AtanUp = N3.frac (52180894157) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104361788314 : Int) * 549755813888 = (52180894157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082F03AtanRatio) = q11EdgeS004G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082F03AtanH0 : Rat := ((991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G000082F03AtanH1 : Rat := ((817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G000082F03AtanH2 : Rat := ((135177835772921297034200612719269402141669304896782033930450702899081752557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G000082F03AtanH3 : Rat := ((15964698444606557558621967867447943735424098741031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G000082F03AtanH4 : Rat := ((13200161570021934111294215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F03AtanP1 : Rat := ((10891382859887423385969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082F03AtanP2 : Rat := ((118622220600649549591024535676706684746068961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082F03AtanP3 : Rat := ((1291960020251699321338345176376538924436031336367552659332993808209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082F03AtanP4 : Rat := ((14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082F03AtanP5 : Rat := ((153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082F03AtanP6 : Rat := ((1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082F03AtanH6_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 6 0 = q11EdgeS004G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082F03AtanH5_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 5 1 = q11EdgeS004G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10891382859887423385969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH6)) = q11EdgeS004G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 5 0 q11EdgeS004G000082F03AtanH6 q11EdgeS004G000082F03AtanH5 q11EdgeS004G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1af64946d6dbfc64 : q11EdgeS004G000082F03AtanH4 = N3.frac (13200161570021934111294215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanH4_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 4 2 = q11EdgeS004G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH4 = N3.frac (13200161570021934111294215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af64946d6dbfc64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10891382859887423385969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10891382859887423385969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH5) = N3.frac (-10891382859887423385969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10891382859887423385969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13200161570021934111294215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH5)) = N3.frac (13200161570021934111294215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13200161570021934111294215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13200161570021934111294215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH5)) = q11EdgeS004G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 4 1 q11EdgeS004G000082F03AtanH5 q11EdgeS004G000082F03AtanH4 q11EdgeS004G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_09b778e907bc8665 : q11EdgeS004G000082F03AtanH3 = N3.frac (15964698444606557558621967867447943735424098741031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanH3_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 3 3 = q11EdgeS004G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH3 = N3.frac (15964698444606557558621967867447943735424098741031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b778e907bc8665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH4 = N3.frac (13200161570021934111294215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1af64946d6dbfc64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10891382859887423385969 : Int) * (13200161570021934111294215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15974223719053505945509327490167068684451318815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH4) = N3.frac (-15974223719053505945509327490167068684451318815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15974223719053505945509327490167068684451318815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15964698444606557558621967867447943735424098741031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH4)) = N3.frac (15964698444606557558621967867447943735424098741031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15964698444606557558621967867447943735424098741031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15964698444606557558621967867447943735424098741031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH4)) = q11EdgeS004G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 3 2 q11EdgeS004G000082F03AtanH4 q11EdgeS004G000082F03AtanH3 q11EdgeS004G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56e5e32c0aaad1d4 : q11EdgeS004G000082F03AtanH2 = N3.frac (135177835772921297034200612719269402141669304896782033930450702899081752557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanH2_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 2 4 = q11EdgeS004G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH2 = N3.frac (135177835772921297034200612719269402141669304896782033930450702899081752557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56e5e32c0aaad1d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH3 = N3.frac (15964698444606557558621967867447943735424098741031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09b778e907bc8665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10891382859887423385969 : Int) * (15964698444606557558621967867447943735424098741031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-173877643002859268742658967587064715409391032528125168982594920089994039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH3) = N3.frac (-173877643002859268742658967587064715409391032528125168982594920089994039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-173877643002859268742658967587064715409391032528125168982594920089994039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135177835772921297034200612719269402141669304896782033930450702899081752557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH3)) = N3.frac (135177835772921297034200612719269402141669304896782033930450702899081752557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135177835772921297034200612719269402141669304896782033930450702899081752557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135177835772921297034200612719269402141669304896782033930450702899081752557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH3)) = q11EdgeS004G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 2 3 q11EdgeS004G000082F03AtanH3 q11EdgeS004G000082F03AtanH2 q11EdgeS004G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ca4bff1a0d3ab7ac : q11EdgeS004G000082F03AtanH1 = N3.frac (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanH1_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 1 5 = q11EdgeS004G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH1 = N3.frac (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca4bff1a0d3ab7ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH2 = N3.frac (135177835772921297034200612719269402141669304896782033930450702899081752557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56e5e32c0aaad1d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10891382859887423385969 : Int) * (135177835772921297034200612719269402141669304896782033930450702899081752557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1472273563573872003603907321754589650823503458299715083386644128302287814859928393818075563672733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH2) = N3.frac (-1472273563573872003603907321754589650823503458299715083386644128302287814859928393818075563672733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1472273563573872003603907321754589650823503458299715083386644128302287814859928393818075563672733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH2)) = N3.frac (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH2)) = q11EdgeS004G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 1 4 q11EdgeS004G000082F03AtanH2 q11EdgeS004G000082F03AtanH1 q11EdgeS004G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b7e819755efebcb3 : q11EdgeS004G000082F03AtanH0 = N3.frac (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanH0_exact : hsum (-q11EdgeS004G000082F03AtanDown ^ 2) 0 6 = q11EdgeS004G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge8 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (-10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F03AtanH0 = N3.frac (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7e819755efebcb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F03AtanH1 = N3.frac (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ca4bff1a0d3ab7ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10891382859887423385969 : Int) * (817938188138828765711271634910013795169570730732412171179451086626647730980966826577386176779563561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2969492654247538069211793068353741312347983493940326303763214051385790183148793804601163348645017083393272266141557025203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH1) = N3.frac (-2969492654247538069211793068353741312347983493940326303763214051385790183148793804601163348645017083393272266141557025203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2969492654247538069211793068353741312347983493940326303763214051385790183148793804601163348645017083393272266141557025203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH1)) = N3.frac (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F03AtanDown ^ 2)) * q11EdgeS004G000082F03AtanH1)) = q11EdgeS004G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F03AtanDown ^ 2) 0 5 q11EdgeS004G000082F03AtanH1 q11EdgeS004G000082F03AtanH0 q11EdgeS004G000082F03AtanH1_exact hBridge33
theorem q11EdgeS004G000082F03AtanP0_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d443bc22f0a2e54d : q11EdgeS004G000082F03AtanP1 = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP1_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP1 = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d443bc22f0a2e54d
  have hBridge2 : q11EdgeS004G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP0 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10891382859887423385969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10891382859887423385969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP0 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 0 q11EdgeS004G000082F03AtanP0 q11EdgeS004G000082F03AtanP1 q11EdgeS004G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4f072f5981709002 : q11EdgeS004G000082F03AtanP2 = N3.frac (118622220600649549591024535676706684746068961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP2_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP2 = N3.frac (118622220600649549591024535676706684746068961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f072f5981709002
  have hBridge2 : q11EdgeS004G000082F03AtanP1 = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d443bc22f0a2e54d
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10891382859887423385969 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (118622220600649549591024535676706684746068961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP1 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (118622220600649549591024535676706684746068961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (118622220600649549591024535676706684746068961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (118622220600649549591024535676706684746068961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP1 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 1 q11EdgeS004G000082F03AtanP1 q11EdgeS004G000082F03AtanP2 q11EdgeS004G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0ebd2de3a38f5e3 : q11EdgeS004G000082F03AtanP3 = N3.frac (1291960020251699321338345176376538924436031336367552659332993808209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP3_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP3 = N3.frac (1291960020251699321338345176376538924436031336367552659332993808209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0ebd2de3a38f5e3
  have hBridge2 : q11EdgeS004G000082F03AtanP2 = N3.frac (118622220600649549591024535676706684746068961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f072f5981709002
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (118622220600649549591024535676706684746068961 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1291960020251699321338345176376538924436031336367552659332993808209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP2 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (1291960020251699321338345176376538924436031336367552659332993808209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1291960020251699321338345176376538924436031336367552659332993808209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1291960020251699321338345176376538924436031336367552659332993808209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP2 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 2 q11EdgeS004G000082F03AtanP2 q11EdgeS004G000082F03AtanP3 q11EdgeS004G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea13401593724dcd : q11EdgeS004G000082F03AtanP4 = N3.frac (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP4_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP4 = N3.frac (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea13401593724dcd
  have hBridge2 : q11EdgeS004G000082F03AtanP3 = N3.frac (1291960020251699321338345176376538924436031336367552659332993808209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d0ebd2de3a38f5e3
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1291960020251699321338345176376538924436031336367552659332993808209 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP3 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP3 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 3 q11EdgeS004G000082F03AtanP3 q11EdgeS004G000082F03AtanP4 q11EdgeS004G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bb384223a71de96 : q11EdgeS004G000082F03AtanP5 = N3.frac (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP5_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP5 = N3.frac (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bb384223a71de96
  have hBridge2 : q11EdgeS004G000082F03AtanP4 = N3.frac (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea13401593724dcd
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14071231220229166389754726416780941420444234621716574719903116685931831823889542567619521 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP4 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP4 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 4 q11EdgeS004G000082F03AtanP4 q11EdgeS004G000082F03AtanP5 q11EdgeS004G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_201ee7b1da135df0 : q11EdgeS004G000082F03AtanP6 = N3.frac (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanP6_exact : (q11EdgeS004G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G000082F03AtanP6 = N3.frac (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_201ee7b1da135df0
  have hBridge2 : q11EdgeS004G000082F03AtanP5 = N3.frac (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7bb384223a71de96
  have hBridge3 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104361788313 : Int) * (104361788313 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10891382859887423385969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F03AtanDown ^ 2) = (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanDown) := pow_two q11EdgeS004G000082F03AtanDown
  have hBridge10 : (q11EdgeS004G000082F03AtanDown ^ 2) = N3.frac (10891382859887423385969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (153255166529516736523442010875688866212710442861016314188693911810820051154246998775396826221998012465921900849 : Int) * (10891382859887423385969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F03AtanP5 * (q11EdgeS004G000082F03AtanDown ^ 2)) = N3.frac (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F03AtanP5 * (q11EdgeS004G000082F03AtanDown ^ 2)) = q11EdgeS004G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F03AtanDown ^ 2) 5 q11EdgeS004G000082F03AtanP5 q11EdgeS004G000082F03AtanP6 q11EdgeS004G000082F03AtanP5_exact hBridge19
def q11EdgeS004G000082F03AtanSeries : QI := ⟨((1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Rat) / (5005 * 2 ^ 520)), ((1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G000082F03AtanShifted : QI := ⟨((1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Rat) / (5005 * 2 ^ 520)), ((1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G000082F03AtanPositive : QI := ⟨((483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Rat) / (95462799072265625 * 2 ^ 520)), ((483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G000082F03AtanValue : QI := ⟨((405764689485 : Rat) / 274877906944), ((811529378971 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_958ad04871b38b78 : q11EdgeS004G000082F03AtanSeries.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2c4918e16d779f0 : q11EdgeS004G000082F03AtanSeries.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanSeries_exact : atser q11EdgeS004G000082F03AtanRatio = q11EdgeS004G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082F03AtanRatio q11EdgeS004G000082F03AtanDown q11EdgeS004G000082F03AtanUp q11EdgeS004G000082F03AtanH0 q11EdgeS004G000082F03AtanP6 q11EdgeS004G000082F03AtanSeries
    q11EdgeS004G000082F03AtanDown_exact q11EdgeS004G000082F03AtanUp_exact q11EdgeS004G000082F03AtanH0_exact q11EdgeS004G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03AtanDown = N3.frac (104361788313) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082F03AtanUp = N3.frac (52180894157) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082F03AtanH0 = N3.frac (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b7e819755efebcb3
  have hBridge7 : q11EdgeS004G000082F03AtanP6 = N3.frac (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_201ee7b1da135df0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104361788313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104361788313 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (104361788313 : Int) * (991196710409212268948317088152805830304588746745310726136040638216763544293335066127812297664208048019429448943366227924557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (103443061268268174417066691091403682259239691100356085726417789525543294817516633348010603610630224664194635061665827804295926968302341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) = N3.frac (103443061268268174417066691091403682259239691100356085726417789525543294817516633348010603610630224664194635061665827804295926968302341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104361788313 : Int) * (1669160693928771320523902270038857056119984701706610146262787963903902244271762737480410642385089729760951874834392831767532275787681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) = N3.frac (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat)) = N3.frac (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((103443061268268174417066691091403682259239691100356085726417789525543294817516633348010603610630224664194635061665827804295926968302341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) - ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat))) = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((103443061268268174417066691091403682259239691100356085726417789525543294817516633348010603610630224664194635061665827804295926968302341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (174196595000174616852700960962495362375260204568303697917095045558143331091335319652292006444905079804822835654847376640807824992149099855172153 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1625714839153503328676457509522518211935641229049313787966190849041103116922543024597178047987759744231484289692695260689196070627693310417211747603678944733113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) + ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat))) = N3.frac (1625714839153503328676457509522518211935641229049313787966190849041103116922543024597178047987759744231484289692695260689196070627693310417211747603678944733113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52180894157 : Int) * 1099511627776 - (104361788313 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082F03AtanUp - q11EdgeS004G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1625714839153503328676457509522518211935641229049313787966190849041103116922543024597178047987759744231484289692695260689196070627693310417211747603678944733113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) + ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F03AtanUp - q11EdgeS004G000082F03AtanDown)) = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082F03AtanSeries.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958ad04871b38b78
  have hBridge52 : q11EdgeS004G000082F03AtanSeries.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2c4918e16d779f0
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) - ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat))) = q11EdgeS004G000082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanH0) + ((q11EdgeS004G000082F03AtanDown * q11EdgeS004G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F03AtanUp - q11EdgeS004G000082F03AtanDown)) = q11EdgeS004G000082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_25ed35e87fffc88c : q11EdgeS004G000082F03AtanShifted.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79062710973eb3b9 : q11EdgeS004G000082F03AtanShifted.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanShifted_exact : atanS q11EdgeS004G000082F03AtanReduced = q11EdgeS004G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082F03AtanReduced q11EdgeS004G000082F03AtanRatio q11EdgeS004G000082F03AtanIndex q11EdgeS004G000082F03AtanSeries q11EdgeS004G000082F03AtanShifted
    q11EdgeS004G000082F03AtanIndex_exact q11EdgeS004G000082F03AtanRatio_exact q11EdgeS004G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03AtanSeries.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958ad04871b38b78
  have hBridge5 : q11EdgeS004G000082F03AtanSeries.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2c4918e16d779f0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G000082F03AtanSeries.lo) = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G000082F03AtanSeries.hi) = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G000082F03AtanShifted.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ed35e87fffc88c
  have hBridge17 : q11EdgeS004G000082F03AtanShifted.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79062710973eb3b9
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G000082F03AtanSeries.lo) = q11EdgeS004G000082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G000082F03AtanSeries.hi) = q11EdgeS004G000082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G000082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3b0a337a640d95c8 : q11EdgeS004G000082F03AtanPositive.lo = N3.frac (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8abd28cf9e3c4beb : q11EdgeS004G000082F03AtanPositive.hi = N3.frac (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F03AtanPositive_exact : atanP q11EdgeS004G000082F03AtanMagnitude = q11EdgeS004G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082F03AtanMagnitude q11EdgeS004G000082F03AtanReduced q11EdgeS004G000082F03AtanShifted q11EdgeS004G000082F03AtanPositive
    q11EdgeS004G000082F03AtanReduced_exact q11EdgeS004G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03AtanMagnitude = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (1224418074212197330581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108200603982197330580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082F03AtanShifted.lo = N3.frac (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25ed35e87fffc88c
  have hBridge24 : q11EdgeS004G000082F03AtanShifted.hi = N3.frac (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79062710973eb3b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1625714839169127680170789050640583106070756026409585521670229029651153197505468010149970974916461876277317067008350194479458710775285027535486585471636927063993 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F03AtanShifted.hi) = N3.frac (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1625714839153369197298307375067541632195700107620284837608673255193706953737463254232237719791627479386521712781245547105741838147679888391967792796790462175303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F03AtanShifted.lo) = N3.frac (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082F03AtanPositive.lo = N3.frac (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b0a337a640d95c8
  have hBridge46 : q11EdgeS004G000082F03AtanPositive.hi = N3.frac (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8abd28cf9e3c4beb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F03AtanShifted.hi) = q11EdgeS004G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F03AtanShifted.lo) = q11EdgeS004G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082F03AtanValue_exact : atanI q11EdgeS004G000082F03AtanArgument = q11EdgeS004G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082F03AtanArgument q11EdgeS004G000082F03AtanMagnitude q11EdgeS004G000082F03AtanPositive q11EdgeS004G000082F03AtanValue
    q11EdgeS004G000082F03AtanMagnitude_exact q11EdgeS004G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03AtanArgument = N3.frac (1224418074212197330581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (1224418074212197330581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224418074212197330581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F03AtanPositive.lo = N3.frac (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b0a337a640d95c8
  have hBridge10 : q11EdgeS004G000082F03AtanPositive.hi = N3.frac (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8abd28cf9e3c4beb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1623058757940 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 70334908317746266980012804768327535407226896690658832951050703791630084873212703224500397432246008173715122865915093553921017976265129255749820242697025528901416527748661248 rfl
  have hInt13 : (483689127540799863957079260219066688895957872995437131518481214614169403231121837000332889827951672677419626006868354612833397550204542306087521826039948130980706600465874923 : Int) * 1099511627776 < ((1623058757940 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 257331491532657534208307483884115139729658972118251952476226762154792908146895219719314938809576997957088634215253669554101629403977998588888365368999512071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS004G000082F03AtanPositive.lo) = N3.frac (1623058757940) 1099511627776 := root129_rdn_cert (1623058757940 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1623058757942 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 73147848998614458040339077993437180756003245983772928841683707844336721950745862097115855549419479839718919478425531710833864654441822096127687568939606207319828135344603135 rfl
  have hInt17 : (483689127541100433166337863435150706228678952870196931794143438118245204178369399026371867721916393751390017885585416561473654293137644787542529027228854216841814093465763861 : Int) * 1099511627776 ≤ (1623058757942 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254518550851789343147981210659005494380882622825137856585593758102086271069362060846699480692403526291084837602743231397188782725801305748510498042756931392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS004G000082F03AtanPositive.hi) = N3.frac (1623058757942) 1099511627776 := root129_rup_cert (1623058757942 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082F03AtanValue.lo = N3.frac (405764689485) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G000082F03AtanValue.hi = N3.frac (811529378971) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623058757940 : Int) * 274877906944 = (405764689485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082F03AtanPositive.lo) = q11EdgeS004G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623058757942 : Int) * 549755813888 = (811529378971 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082F03AtanPositive.hi) = q11EdgeS004G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082F03 : EV := ⟨⟨((1413594787895 : Rat) / 274877906944), ((1413594787897 : Rat) / 274877906944)⟩, ⟨((482132288847 : Rat) / 274877906944), ((1928529155389 : Rat) / 1099511627776)⟩, ⟨((405764689485 : Rat) / 274877906944), ((811529378971 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G000082F03AtU_exact : edge q11EdgeS004G000082F03U q11EdgeS004G000082Y = q11EdgeS004G000082F03 := by
  refine q11Edge082_exact q11EdgeS004G000082F03U q11EdgeS004G000082Y q11EdgeS004G000082F03LogArgument q11EdgeS004G000082F03AtanArgument q11EdgeS004G000082F03LogValue q11EdgeS004G000082F03AtanValue q11EdgeS004G000082F03
    q11EdgeS004G000082F03LogArgument_exact q11EdgeS004G000082F03AtanArgument_exact q11EdgeS004G000082F03LogValue_exact q11EdgeS004G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F03U = N3.frac (1224418074212197330581) (212877805902500845000) := rfl
  have hBridge5 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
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
  have hInt17 : 0 < (212877805902500845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212877805902500844999 rfl
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (1224418074212197330581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1224418074212197330581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082F03LogValue.lo = N3.frac (482132288847) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G000082F03LogValue.hi = N3.frac (1928529155389) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (482132288847 : Int) * (274877906944 : Int) = (482132288847 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) = N3.frac (482132288847) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928529155389 : Int) * (1099511627776 : Int) = (1928529155389 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) = N3.frac (1928529155389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082F03AtanValue.lo = N3.frac (405764689485) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G000082F03AtanValue.hi = N3.frac (811529378971) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((482132288847 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (207254381903 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (207254381903) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1224418074212197330581 : Int) * (207254381903 : Int) * (58515405721310521208791367680000 : Int) = (253766011161710541413031714875643 : Int) * 212877805902500845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (253766011161710541413031714875643) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (405764689485 : Int) * (91430321439547689388736512 : Int) = (73682727688450283643046875 : Int) * 42575561180500169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.lo) = N3.frac (73682727688450283643046875) (91430321439547689388736512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (91430321439547689388736512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (58515405721310521208791367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((253766011161710541413031714875643 : Int) * 91430321439547689388736512 + (73682727688450283643046875 : Int) * 58515405721310521208791367680000) * (58515405721310521208791367680000 : Int) = (300922956882318722944581714875643 : Int) * 58515405721310521208791367680000 * 91430321439547689388736512 := rfl
  have hBridge57 : ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.lo)) = N3.frac (300922956882318722944581714875643) (58515405721310521208791367680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928529155389 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (829017527613 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (829017527613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1224418074212197330581 : Int) * (829017527613 : Int) * (234061622885242084835165470720000 : Int) = (1015064044648066583726339056833153 : Int) * 212877805902500845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (1015064044648066583726339056833153) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (811529378971 : Int) * (182860642879095378777473024 : Int) = (147365455377082157083328125 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.hi) = N3.frac (147365455377082157083328125) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1015064044648066583726339056833153 : Int) * 182860642879095378777473024 + (147365455377082157083328125 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (1203691827530731744792999056833153 : Int) * 234061622885242084835165470720000 * 182860642879095378777473024 := rfl
  have hBridge77 : ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.hi)) = N3.frac (1203691827530731744792999056833153) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58515405721310521208791367680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5654379151580 : Int) * 58515405721310521208791367680000 ≤ (300922956882318722944581714875643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22058299745271542697515410259968 rfl
  have hInt80 : (300922956882318722944581714875643 : Int) * 1099511627776 < ((5654379151580 : Int)+1) * 58515405721310521208791367680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36457105976038978511275957420031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.lo))) = N3.frac (5654379151580) 1099511627776 := root129_rdn_cert (5654379151580 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5654379151588 : Int)-1) * 234061622885242084835165470720000 < (1203691827530731744792999056833153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51628668376992074941700639817727 rfl
  have hInt84 : (1203691827530731744792999056833153 : Int) * 1099511627776 ≤ (5654379151588 : Int) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182432954508250009893464830902272 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.hi))) = N3.frac (5654379151588) 1099511627776 := root129_rup_cert (5654379151588 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082F03.g.lo = N3.frac (1413594787895) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5654379151580 : Int) * 274877906944 = (1413594787895 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.lo))) = q11EdgeS004G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082F03.g.hi = N3.frac (1413594787897) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5654379151588 : Int) * 274877906944 = (1413594787897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F03AtanValue.hi))) = q11EdgeS004G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082F03.l.lo = N3.frac (482132288847) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (482132288847 : Int) * 274877906944 = (482132288847 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.lo) = q11EdgeS004G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082F03.l.hi = N3.frac (1928529155389) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928529155389 : Int) * 1099511627776 = (1928529155389 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F03LogValue.hi) = q11EdgeS004G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082F03.a.lo = N3.frac (405764689485) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405764689485 : Int) * 274877906944 = (405764689485 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G000082F03AtanValue.lo = q11EdgeS004G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082F03.a.hi = N3.frac (811529378971) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811529378971 : Int) * 549755813888 = (811529378971 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G000082F03AtanValue.hi = q11EdgeS004G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082F03_exact : edge (q11EdgeS004G000082X + frequencyEdge 3) q11EdgeS004G000082Y = q11EdgeS004G000082F03 := by
  rw [q11EdgeS004G000082F03U_exact]
  exact q11EdgeS004G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
