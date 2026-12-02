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
def q11EdgeS004G000082F02U : Rat := ((1011540268309696485581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082F02LogArgument : Rat := ((1036720214798713692395337664597222540907561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082F02AtanArgument : Rat := ((1011540268309696485581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082F02U_exact : q11EdgeS004G000082X + frequencyEdge 2 = q11EdgeS004G000082F02U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 2 + (5 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (1011540268309696485581 : Int) * 212877805902500845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G000082X + frequencyEdge 2) = N3.frac (1011540268309696485581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082F02U = N3.frac (1011540268309696485581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1011540268309696485581 : Int) * 212877805902500845000 = (1011540268309696485581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X + frequencyEdge 2) = q11EdgeS004G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082F02LogArgument_exact : q11EdgeS004G000082F02U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082F02LogArgument := by
  have hBridge1 : q11EdgeS004G000082F02U = N3.frac (1011540268309696485581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1011540268309696485581 : Int) * (1011540268309696485581 : Int) * (45316960245862823602998225225714025000000 : Int) = (1023213714412052756142437664597222540907561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082F02U * q11EdgeS004G000082F02U) = N3.frac (1023213714412052756142437664597222540907561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02U ^ 2) = (q11EdgeS004G000082F02U * q11EdgeS004G000082F02U) := pow_two q11EdgeS004G000082F02U
  have hBridge8 : (q11EdgeS004G000082F02U ^ 2) = N3.frac (1023213714412052756142437664597222540907561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1023213714412052756142437664597222540907561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082F02U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082F02LogArgument = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 = (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082F02U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082F02AtanArgument_exact : q11EdgeS004G000082F02U / q11EdgeS004G000082Y = q11EdgeS004G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G000082F02U = N3.frac (1011540268309696485581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1011540268309696485581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (1011540268309696485581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082F02U / q11EdgeS004G000082Y) = N3.frac (1011540268309696485581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082F02AtanArgument = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1011540268309696485581 : Int) * 116217470230000000000 = (1011540268309696485581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082F02U / q11EdgeS004G000082Y) = q11EdgeS004G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082F02LogK : Int := 5
def q11EdgeS004G000082F02LogDown : Rat := ((196512713717 : Rat) / 274877906944)
def q11EdgeS004G000082F02LogUp : Rat := ((786050854869 : Rat) / 1099511627776)
def q11EdgeS004G000082F02LogY : Rat := ((-78365193227 : Rat) / 471390620661)
theorem q11EdgeS004G000082F02LogK_exact : logRed q11EdgeS004G000082F02LogArgument = q11EdgeS004G000082F02LogK := by
  have hBridge1 : q11EdgeS004G000082F02LogArgument = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22370904585410340201056157350564234390041 : Int) * 1036720214798713692395337664597222540907561 + (-511781215712619783246908097804412834100296 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082F02LogArgument.num = (1036720214798713692395337664597222540907561 : Int) ∧ q11EdgeS004G000082F02LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (22370904585410340201056157350564234390041) (-511781215712619783246908097804412834100296) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1036720214798713692395337664597222540907561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1036720214798713692395337664597222540907561 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1036720214798713692395337664597222540907561 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (725071363933805177647971603611424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1036720214798713692395337664597222540907561 : Int) * 1 * (725071363933805177647971603611424400000000 : Int) = (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082F02LogArgument / pow2z (4 : Int)) = N3.frac (1036720214798713692395337664597222540907561) (725071363933805177647971603611424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (725071363933805177647971603611424400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725071363933805177647971603611424399999999 rfl
  have hInt41 : (4 : Int) * 725071363933805177647971603611424400000000 < (1036720214798713692395337664597222540907561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209875188660920366594126579345970022722682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 135 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1036720214798713692395337664597222540907561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082F02LogArgument (4) he hBridge42
theorem q11EdgeS004G000082F02LogDown_exact : rdn (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK) = q11EdgeS004G000082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogArgument = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036720214798713692395337664597222540907561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK) = N3.frac (1036720214798713692395337664597222540907561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1450142727867610355295943207222848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786050854868 : Int) * 1450142727867610355295943207222848800000000 ≤ (1036720214798713692395337664597222540907561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669449607871698944556511939483185056014336 rfl
  have hInt18 : (1036720214798713692395337664597222540907561 : Int) * 1099511627776 < ((786050854868 : Int)+1) * 1450142727867610355295943207222848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780693119995911410739431267739663743985663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK)) = N3.frac (786050854868) 1099511627776 := root129_rdn_cert (786050854868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F02LogDown = N3.frac (196512713717) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786050854868 : Int) * 274877906944 = (196512713717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK)) = q11EdgeS004G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F02LogUp_exact : rup (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK) = q11EdgeS004G000082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogArgument = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1450142727867610355295943207222848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036720214798713692395337664597222540907561 : Int) * 1 * (1450142727867610355295943207222848800000000 : Int) = (1036720214798713692395337664597222540907561 : Int) * 45316960245862823602998225225714025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK) = N3.frac (1036720214798713692395337664597222540907561) (1450142727867610355295943207222848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1450142727867610355295943207222848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786050854869 : Int)-1) * 1450142727867610355295943207222848800000000 < (1036720214798713692395337664597222540907561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 669449607871698944556511939483185056014335 rfl
  have hInt18 : (1036720214798713692395337664597222540907561 : Int) * 1099511627776 ≤ (786050854869 : Int) * 1450142727867610355295943207222848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780693119995911410739431267739663743985664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK)) = N3.frac (786050854869) 1099511627776 := root129_rup_cert (786050854869 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F02LogUp = N3.frac (786050854869) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786050854869 : Int) * 1099511627776 = (786050854869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082F02LogArgument / pow2z q11EdgeS004G000082F02LogK)) = q11EdgeS004G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F02LogY_exact : logCoordinate q11EdgeS004G000082F02LogDown = q11EdgeS004G000082F02LogY := by
  have hBridge1 : q11EdgeS004G000082F02LogDown = N3.frac (196512713717) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((196512713717 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-78365193227 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082F02LogDown - (1 : Rat)) = N3.frac (-78365193227) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((196512713717 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (471390620661 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082F02LogDown + (1 : Rat)) = N3.frac (471390620661) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78365193227 : Int) * 274877906944 * (471390620661 : Int) = (-78365193227 : Int) * 274877906944 * (471390620661 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082F02LogDown - (1 : Rat)) / (q11EdgeS004G000082F02LogDown + (1 : Rat))) = N3.frac (-78365193227) (471390620661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082F02LogDown = ((q11EdgeS004G000082F02LogDown - (1 : Rat)) / (q11EdgeS004G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082F02LogDown = N3.frac (-78365193227) (471390620661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt23 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78365193227 : Int) * 471390620661 = (-78365193227 : Int) * 471390620661 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082F02LogDown = q11EdgeS004G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082F02LogH0 : Rat := ((210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492 : Rat) / 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385)
def q11EdgeS004G000082F02LogH1 : Rat := ((318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883 : Rat) / 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185)
def q11EdgeS004G000082F02LogH2 : Rat := ((861887822120436183963341728334016187264390435729487286964389354540536672 : Rat) / 4224218281578516355348389656228773316280862646674874017201785962248514985)
def q11EdgeS004G000082F02LogH3 : Rat := ((555084791466301736826198979993196172128054702215 : Rat) / 3802020667657777501996270343392107500230796698557)
def q11EdgeS004G000082F02LogH4 : Rat := ((277730024589370691211988 : Rat) / 2444300289718790800846131)
def q11EdgeS004G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F02LogP1 : Rat := ((6141103509505046673529 : Rat) / 222209117247162800076921)
def q11EdgeS004G000082F02LogP2 : Rat := ((37713152314455200879290510768964708309313841 : Rat) / 49376891787763344181769744719378019483516840241)
def q11EdgeS004G000082F02LogP3 : Rat := ((231600372032799207667818947699670606824969664130184810005528014889 : Rat) / 10971995536567574948956856249944865756573669212142529914809833668177961)
def q11EdgeS004G000082F02LogP4 : Rat := ((1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281 : Rat) / 2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081)
def q11EdgeS004G000082F02LogP5 : Rat := ((8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649 : Rat) / 541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601)
def q11EdgeS004G000082F02LogP6 : Rat := ((53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321 : Rat) / 120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521)
theorem q11EdgeS004G000082F02LogH6_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 6 0 = q11EdgeS004G000082F02LogH6 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082F02LogH5_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 5 1 = q11EdgeS004G000082F02LogH5 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 222209117247162800076921 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH6)) = q11EdgeS004G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 5 0 q11EdgeS004G000082F02LogH6 q11EdgeS004G000082F02LogH5 q11EdgeS004G000082F02LogH6_exact hBridge32
theorem q11EdgeS004G000082F02LogH4_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 4 2 = q11EdgeS004G000082F02LogH4 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH4 = N3.frac (277730024589370691211988) (2444300289718790800846131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (1 : Int) * (2444300289718790800846131 : Int) = (6141103509505046673529 : Int) * 222209117247162800076921 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH5) = N3.frac (6141103509505046673529) (2444300289718790800846131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2444300289718790800846131 + (6141103509505046673529 : Int) * 9) * (2444300289718790800846131 : Int) = (277730024589370691211988 : Int) * 9 * 2444300289718790800846131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH5)) = N3.frac (277730024589370691211988) (2444300289718790800846131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277730024589370691211988 : Int) * 2444300289718790800846131 = (277730024589370691211988 : Int) * 2444300289718790800846131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH5)) = q11EdgeS004G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 4 1 q11EdgeS004G000082F02LogH5 q11EdgeS004G000082F02LogH4 q11EdgeS004G000082F02LogH5_exact hBridge32
theorem q11EdgeS004G000082F02LogH3_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 3 3 = q11EdgeS004G000082F02LogH3 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH3 = N3.frac (555084791466301736826198979993196172128054702215) (3802020667657777501996270343392107500230796698557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH4 = N3.frac (277730024589370691211988) (2444300289718790800846131) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2444300289718790800846131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543145809665396785999467191913158214318685242651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (277730024589370691211988 : Int) * (543145809665396785999467191913158214318685242651 : Int) = (1705568828700707260961684011433993972767065652 : Int) * 222209117247162800076921 * 2444300289718790800846131 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH4) = N3.frac (1705568828700707260961684011433993972767065652) (543145809665396785999467191913158214318685242651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543145809665396785999467191913158214318685242651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3802020667657777501996270343392107500230796698557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543145809665396785999467191913158214318685242651 + (1705568828700707260961684011433993972767065652 : Int) * 7) * (3802020667657777501996270343392107500230796698557 : Int) = (555084791466301736826198979993196172128054702215 : Int) * 7 * 543145809665396785999467191913158214318685242651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH4)) = N3.frac (555084791466301736826198979993196172128054702215) (3802020667657777501996270343392107500230796698557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3802020667657777501996270343392107500230796698557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3802020667657777501996270343392107500230796698557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (555084791466301736826198979993196172128054702215 : Int) * 3802020667657777501996270343392107500230796698557 = (555084791466301736826198979993196172128054702215 : Int) * 3802020667657777501996270343392107500230796698557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH4)) = q11EdgeS004G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 3 2 q11EdgeS004G000082F02LogH4 q11EdgeS004G000082F02LogH3 q11EdgeS004G000082F02LogH4_exact hBridge32
theorem q11EdgeS004G000082F02LogH2_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 2 4 = q11EdgeS004G000082F02LogH2 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH2 = N3.frac (861887822120436183963341728334016187264390435729487286964389354540536672) (4224218281578516355348389656228773316280862646674874017201785962248514985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH3 = N3.frac (555084791466301736826198979993196172128054702215) (3802020667657777501996270343392107500230796698557) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3802020667657777501996270343392107500230796698557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (844843656315703271069677931245754663256172529334974803440357192449702997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (555084791466301736826198979993196172128054702215 : Int) * (844843656315703271069677931245754663256172529334974803440357192449702997 : Int) = (3408833160946582578732759417652304801643581278902496704806432418166735 : Int) * 222209117247162800076921 * 3802020667657777501996270343392107500230796698557 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH3) = N3.frac (3408833160946582578732759417652304801643581278902496704806432418166735) (844843656315703271069677931245754663256172529334974803440357192449702997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (844843656315703271069677931245754663256172529334974803440357192449702997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4224218281578516355348389656228773316280862646674874017201785962248514985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 844843656315703271069677931245754663256172529334974803440357192449702997 + (3408833160946582578732759417652304801643581278902496704806432418166735 : Int) * 5) * (4224218281578516355348389656228773316280862646674874017201785962248514985 : Int) = (861887822120436183963341728334016187264390435729487286964389354540536672 : Int) * 5 * 844843656315703271069677931245754663256172529334974803440357192449702997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH3)) = N3.frac (861887822120436183963341728334016187264390435729487286964389354540536672) (4224218281578516355348389656228773316280862646674874017201785962248514985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4224218281578516355348389656228773316280862646674874017201785962248514985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4224218281578516355348389656228773316280862646674874017201785962248514985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (861887822120436183963341728334016187264390435729487286964389354540536672 : Int) * 4224218281578516355348389656228773316280862646674874017201785962248514985 = (861887822120436183963341728334016187264390435729487286964389354540536672 : Int) * 4224218281578516355348389656228773316280862646674874017201785962248514985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH3)) = q11EdgeS004G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 2 3 q11EdgeS004G000082F02LogH3 q11EdgeS004G000082F02LogH2 q11EdgeS004G000082F02LogH3_exact hBridge32
theorem q11EdgeS004G000082F02LogH1_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 1 5 = q11EdgeS004G000082F02LogH1 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH1 = N3.frac (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883) (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH2 = N3.frac (861887822120436183963341728334016187264390435729487286964389354540536672) (4224218281578516355348389656228773316280862646674874017201785962248514985) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4224218281578516355348389656228773316280862646674874017201785962248514985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (861887822120436183963341728334016187264390435729487286964389354540536672 : Int) * (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) = (5292942329223472047464928173159363966845921697999113276748961845989194726953859506380036155488 : Int) * 222209117247162800076921 * 4224218281578516355348389656228773316280862646674874017201785962248514985 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH2) = N3.frac (5292942329223472047464928173159363966845921697999113276748961845989194726953859506380036155488) (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 + (5292942329223472047464928173159363966845921697999113276748961845989194726953859506380036155488 : Int) * 3) * (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) = (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883 : Int) * 3 * 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH2)) = N3.frac (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883) (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883 : Int) * 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 = (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883 : Int) * 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH2)) = q11EdgeS004G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 1 4 q11EdgeS004G000082F02LogH2 q11EdgeS004G000082F02LogH1 q11EdgeS004G000082F02LogH2_exact hBridge32
theorem q11EdgeS004G000082F02LogH0_exact : hsum (q11EdgeS004G000082F02LogY ^ 2) 0 6 = q11EdgeS004G000082F02LogH0 := by
  have hBridge1 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt2 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge6 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge8 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F02LogH0 = N3.frac (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492) (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F02LogH1 = N3.frac (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883) (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185) := rfl
  have hInt19 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6141103509505046673529 : Int) * (318179547465519840081828098024337126666254837324647050569370447471975000422065220351938709875883 : Int) * (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) = (1953973535593231468468056737970132020037511456090660101405479325625107444203660407145161436722749081862349529611601107 : Int) * 222209117247162800076921 * 938659815408889104103089509553533288098226746879943811877864456877957417085334082536676021161185 := rfl
  have hBridge23 : ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH1) = N3.frac (1953973535593231468468056737970132020037511456090660101405479325625107444203660407145161436722749081862349529611601107) (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 + (1953973535593231468468056737970132020037511456090660101405479325625107444203660407145161436722749081862349529611601107 : Int) * 1) * (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) = (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492 : Int) * 1 * 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH1)) = N3.frac (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492) (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492 : Int) * 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 = (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492 : Int) * 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F02LogY ^ 2) * q11EdgeS004G000082F02LogH1)) = q11EdgeS004G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 0 5 q11EdgeS004G000082F02LogH1 q11EdgeS004G000082F02LogH0 q11EdgeS004G000082F02LogH1_exact hBridge32
theorem q11EdgeS004G000082F02LogP0_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F02LogP0 := by
  have hBridge1 : q11EdgeS004G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082F02LogP1_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F02LogP1 := by
  have hBridge1 : q11EdgeS004G000082F02LogP1 = N3.frac (6141103509505046673529) (222209117247162800076921) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6141103509505046673529 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 1 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP0 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6141103509505046673529 : Int) * 222209117247162800076921 = (6141103509505046673529 : Int) * 222209117247162800076921 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP0 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 0 q11EdgeS004G000082F02LogP0 q11EdgeS004G000082F02LogP1 q11EdgeS004G000082F02LogP0_exact hBridge19
theorem q11EdgeS004G000082F02LogP2_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F02LogP2 := by
  have hBridge1 : q11EdgeS004G000082F02LogP2 = N3.frac (37713152314455200879290510768964708309313841) (49376891787763344181769744719378019483516840241) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP1 = N3.frac (6141103509505046673529) (222209117247162800076921) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49376891787763344181769744719378019483516840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6141103509505046673529 : Int) * (6141103509505046673529 : Int) * (49376891787763344181769744719378019483516840241 : Int) = (37713152314455200879290510768964708309313841 : Int) * 222209117247162800076921 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP1 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (37713152314455200879290510768964708309313841) (49376891787763344181769744719378019483516840241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49376891787763344181769744719378019483516840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49376891787763344181769744719378019483516840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37713152314455200879290510768964708309313841 : Int) * 49376891787763344181769744719378019483516840241 = (37713152314455200879290510768964708309313841 : Int) * 49376891787763344181769744719378019483516840241 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP1 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 1 q11EdgeS004G000082F02LogP1 q11EdgeS004G000082F02LogP2 q11EdgeS004G000082F02LogP1_exact hBridge19
theorem q11EdgeS004G000082F02LogP3_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F02LogP3 := by
  have hBridge1 : q11EdgeS004G000082F02LogP3 = N3.frac (231600372032799207667818947699670606824969664130184810005528014889) (10971995536567574948956856249944865756573669212142529914809833668177961) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP2 = N3.frac (37713152314455200879290510768964708309313841) (49376891787763344181769744719378019483516840241) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (49376891787763344181769744719378019483516840241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10971995536567574948956856249944865756573669212142529914809833668177961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37713152314455200879290510768964708309313841 : Int) * (6141103509505046673529 : Int) * (10971995536567574948956856249944865756573669212142529914809833668177961 : Int) = (231600372032799207667818947699670606824969664130184810005528014889 : Int) * 49376891787763344181769744719378019483516840241 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP2 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (231600372032799207667818947699670606824969664130184810005528014889) (10971995536567574948956856249944865756573669212142529914809833668177961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10971995536567574948956856249944865756573669212142529914809833668177961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10971995536567574948956856249944865756573669212142529914809833668177961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231600372032799207667818947699670606824969664130184810005528014889 : Int) * 10971995536567574948956856249944865756573669212142529914809833668177961 = (231600372032799207667818947699670606824969664130184810005528014889 : Int) * 10971995536567574948956856249944865756573669212142529914809833668177961 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP2 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 2 q11EdgeS004G000082F02LogP2 q11EdgeS004G000082F02LogP3 q11EdgeS004G000082F02LogP2_exact hBridge19
theorem q11EdgeS004G000082F02LogP4_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F02LogP4 := by
  have hBridge1 : q11EdgeS004G000082F02LogP4 = N3.frac (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281) (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP3 = N3.frac (231600372032799207667818947699670606824969664130184810005528014889) (10971995536567574948956856249944865756573669212142529914809833668177961) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (10971995536567574948956856249944865756573669212142529914809833668177961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231600372032799207667818947699670606824969664130184810005528014889 : Int) * (6141103509505046673529 : Int) * (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 : Int) = (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281 : Int) * 10971995536567574948956856249944865756573669212142529914809833668177961 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP3 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281) (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281 : Int) * 2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 = (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281 : Int) * 2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP3 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 3 q11EdgeS004G000082F02LogP3 q11EdgeS004G000082F02LogP4 q11EdgeS004G000082F02LogP3_exact hBridge19
theorem q11EdgeS004G000082F02LogP5_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F02LogP5 := by
  have hBridge1 : q11EdgeS004G000082F02LogP5 = N3.frac (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649) (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP4 = N3.frac (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281) (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1422281857493297674784506729610153471275336419714397142748732631125938945521908234173281 : Int) * (6141103509505046673529 : Int) * (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 : Int) = (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649 : Int) * 2438077442620491179488544180658528021034355186701152758124323264618071213208659954640716938081 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP4 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649) (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649 : Int) * 541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 = (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649 : Int) * 541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP4 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 4 q11EdgeS004G000082F02LogP4 q11EdgeS004G000082F02LogP5 q11EdgeS004G000082F02LogP4_exact hBridge19
theorem q11EdgeS004G000082F02LogP6_exact : (q11EdgeS004G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F02LogP6 := by
  have hBridge1 : q11EdgeS004G000082F02LogP6 = N3.frac (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321) (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521) := rfl
  have hBridge2 : q11EdgeS004G000082F02LogP5 = N3.frac (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649) (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601) := rfl
  have hBridge3 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hInt4 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge8 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge10 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge9.trans hBridge8
  have hInt11 : (541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8734380106557447015548312309105533270174221849914361983190956719485175858095121763560119367604638930421778649 : Int) * (6141103509505046673529 : Int) * (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 : Int) = (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321 : Int) * 541763036304919558622897206261121939706507429178978055310483763095308804026039546767709797486018609271445174394128601 * 222209117247162800076921 := rfl
  have hBridge15 : (q11EdgeS004G000082F02LogP5 * (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321) (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321 : Int) * 120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 = (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321 : Int) * 120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 := rfl
  have hBridge19 : (q11EdgeS004G000082F02LogP5 * (q11EdgeS004G000082F02LogY ^ 2)) = q11EdgeS004G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02LogY ^ 2) 5 q11EdgeS004G000082F02LogP5 q11EdgeS004G000082F02LogP6 q11EdgeS004G000082F02LogP5_exact hBridge19
def q11EdgeS004G000082F02LogPositive : QI := ⟨((3441620937749 : Rat) / 1099511627776), ((1720810469043 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082F02LogPositive_exact : logPos q11EdgeS004G000082F02LogArgument q11EdgeS004G000082F02LogK = q11EdgeS004G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082F02LogArgument q11EdgeS004G000082F02LogK q11EdgeS004G000082F02LogDown q11EdgeS004G000082F02LogUp q11EdgeS004G000082F02LogY q11EdgeS004G000082F02LogH0 q11EdgeS004G000082F02LogP6 q11EdgeS004G000082F02LogPositive
    q11EdgeS004G000082F02LogDown_exact q11EdgeS004G000082F02LogUp_exact q11EdgeS004G000082F02LogY_exact q11EdgeS004G000082F02LogH0_exact q11EdgeS004G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02LogDown = N3.frac (196512713717) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G000082F02LogUp = N3.frac (786050854869) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G000082F02LogY = N3.frac (-78365193227) (471390620661) := rfl
  have hBridge7 : q11EdgeS004G000082F02LogH0 = N3.frac (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492) (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385) := rfl
  have hBridge8 : q11EdgeS004G000082F02LogP6 = N3.frac (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321) (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (196512713717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196512713716 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (471390620661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471390620660 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78365193227 : Int) * 1 < (0 : Int) * 471390620661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78365193226 rfl
  have hBridge16 : q11EdgeS004G000082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082F02LogY) = N3.frac (78365193227) (471390620661) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78365193227) (471390620661))
  have hInt18 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78365193227 : Int) * (210532742512987261538283481148502078807042871689997211395941728117318996994228885912713433468839913651368741671351112492 : Int) * (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) = (-16498439047640484307437170258104577287325096288459599514134139927546002124650578848414726469664248716819506554103276860596993491684 : Int) * 471390620661 * 208578768977394030069815424410531946787005360233906551294536248791693889550025225505568272032117164569506392141739511385 := rfl
  have hBridge22 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0) = N3.frac (-16498439047640484307437170258104577287325096288459599514134139927546002124650578848414726469664248716819506554103276860596993491684) (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16498439047640484307437170258104577287325096288459599514134139927546002124650578848414726469664248716819506554103276860596993491684 : Int) * (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) = (-32996878095280968614874340516209154574650192576919199028268279855092004249301157696829452939328497433639013108206553721193986983368 : Int) * 1 * 98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) = N3.frac (-32996878095280968614874340516209154574650192576919199028268279855092004249301157696829452939328497433639013108206553721193986983368) (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56748211877290958807442001381696277731833924455054772701163763525780666081792719644480664982695093393857102032823867875363078516852639452648984256701381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78365193227 : Int) * (53638732325731001395420029455421226890486913239362687700055500540230514239601036762539836774003959395306081728033831128613005682321 : Int) * (56748211877290958807442001381696277731833924455054772701163763525780666081792719644480664982695093393857102032823867875363078516852639452648984256701381 : Int) = (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 471390620661 * 120384686054458786908922250584660912632018560753904063773761933089215963418663205103114454015942106122772171168088713206165279842813566117521 := rfl
  have hBridge32 : ((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) = N3.frac (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867) (56748211877290958807442001381696277731833924455054772701163763525780666081792719644480664982695093393857102032823867875363078516852639452648984256701381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (471390620661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78365193227 : Int) * (-78365193227 : Int) * (222209117247162800076921 : Int) = (6141103509505046673529 : Int) * 471390620661 * 471390620661 := rfl
  have hBridge37 : (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) = N3.frac (6141103509505046673529) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082F02LogY ^ 2) = (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogY) := pow_two q11EdgeS004G000082F02LogY
  have hBridge39 : (q11EdgeS004G000082F02LogY ^ 2) = N3.frac (6141103509505046673529) (222209117247162800076921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 222209117247162800076921 - (6141103509505046673529 : Int) * 1) * (222209117247162800076921 : Int) = (216068013737657753403392 : Int) * 1 * 222209117247162800076921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2)) = N3.frac (216068013737657753403392) (222209117247162800076921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (56748211877290958807442001381696277731833924455054772701163763525780666081792719644480664982695093393857102032823867875363078516852639452648984256701381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (222209117247162800076921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (55179884495250485225067472875823906056923912241827784585208644430310740991555190188743517067793893513086831211968116435861798780128418422749853030285312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (216068013737657753403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 222209117247162800076921 * (55179884495250485225067472875823906056923912241827784585208644430310740991555190188743517067793893513086831211968116435861798780128418422749853030285312 : Int) = (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 56748211877290958807442001381696277731833924455054772701163763525780666081792719644480664982695093393857102032823867875363078516852639452648984256701381 * (216068013737657753403392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))) = N3.frac (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867) (55179884495250485225067472875823906056923912241827784585208644430310740991555190188743517067793893513086831211968116435861798780128418422749853030285312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (55179884495250485225067472875823906056923912241827784585208644430310740991555190188743517067793893513086831211968116435861798780128418422749853030285312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * (27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 : Int) = (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 1 * 55179884495250485225067472875823906056923912241827784585208644430310740991555190188743517067793893513086831211968116435861798780128418422749853030285312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2)))) = N3.frac (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867) (27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G000082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G000082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((786050854869 : Int) * 274877906944 - (196512713717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786050854868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (196512713717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (786050854868 : Int) = (1 : Int) * 1099511627776 * (196512713717 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) / q11EdgeS004G000082F02LogDown) = N3.frac (1) (786050854868) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32996878095280968614874340516209154574650192576919199028268279855092004249301157696829452939328497433639013108206553721193986983368 : Int) * 27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 - (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485) * (10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560 : Int) = (-3564784956413805970126446226297882045518355816382437947322337267199533436520650943302952375971936497193602507981929078700786621406731007211314669642740923 : Int) * 98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 * 27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) = N3.frac (-3564784956413805970126446226297882045518355816382437947322337267199533436520650943302952375971936497193602507981929078700786621406731007211314669642740923) (10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3564784956413805970126446226297882045518355816382437947322337267199533436520650943302952375971936497193602507981929078700786621406731007211314669642740923 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560) * (202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000 : Int) = (634168712692947806403594904908284773100379949220204575768477826198523670877088562086595913722583971117433234592538815174711327844274263097673561582709382928514455716977 : Int) * 10622127765335718405825488528596101915957853106551848532652664052834817640874374111333127035550324501269215008303862413903396265174720546379346708329922560 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogK : Rat) * L2.lo)) = N3.frac (634168712692947806403594904908284773100379949220204575768477826198523670877088562086595913722583971117433234592538815174711327844274263097673561582709382928514455716977) (202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32996878095280968614874340516209154574650192576919199028268279855092004249301157696829452939328497433639013108206553721193986983368 : Int) * 27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 + (4203409623157241028376297241100116027950415324117441523948905518459367135507910221285964824079860608476223171425625239186845678800334142839867 : Int) * 98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485) * (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) = (-1188261651059060186765123544816044389957088824953539382583969097919625395768979416320620501860581194217369946485079078901018395744286611511685793218681111 : Int) * 98322075364961104112966390074591784461095081530195097351405475336079293896507573059276315264728997932291097066101441355962025725485 * 27589942247625242612533736437911953028461956120913892292604322215155370495777595094371758533896946756543415605984058217930899390064209211374926515142656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) = N3.frac (-1188261651059060186765123544816044389957088824953539382583969097919625395768979416320620501860581194217369946485079078901018395744286611511685793218681111) (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786050854868 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1188261651059060186765123544816044389957088824953539382583969097919625395768979416320620501860581194217369946485079078901018395744286611511685793218681111 : Int) * 786050854868 + (1 : Int) * 3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520) * (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) = (-1188261651054555759051338422613620478117968283995558749415770254403637953249472267775038929221584688153483049115243965469009145175301877697191193232136471 : Int) * 3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 * 786050854868 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) / q11EdgeS004G000082F02LogDown)) = N3.frac (-1188261651054555759051338422613620478117968283995558749415770254403637953249472267775038929221584688153483049115243965469009145175301877697191193232136471) (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1188261651054555759051338422613620478117968283995558749415770254403637953249472267775038929221584688153483049115243965469009145175301877697191193232136471 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520) * (67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000 : Int) = (211389570918313094109842542951832961496472541101551080517483940275310113621496825308276682013767018688275035639567361436411606637345830099007706303785697990509004144261 : Int) * 3540709255111906135275162842865367305319284368850616177550888017611605880291458037111042345183441500423071669434620804634465421724906848793115569443307520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) / q11EdgeS004G000082F02LogDown)) + ((q11EdgeS004G000082F02LogK : Rat) * L2.hi)) = N3.frac (211389570918313094109842542951832961496472541101551080517483940275310113621496825308276682013767018688275035639567361436411606637345830099007706303785697990509004144261) (67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3441620937749 : Int) * 202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000 ≤ (634168712692947806403594904908284773100379949220204575768477826198523670877088562086595913722583971117433234592538815174711327844274263097673561582709382928514455716977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50106821658437853615280786983610159471786557427110669620131243869955683956810706472097126696149132750989538621282980463907443162765213257814626690635050920050427953152 rfl
  have hInt115 : (634168712692947806403594904908284773100379949220204575768477826198523670877088562086595913722583971117433234592538815174711327844274263097673561582709382928514455716977 : Int) * 1099511627776 < ((3441620937749 : Int)+1) * 202601008707727783314237375804826772994191228991543741848996430451103546922194940783178845129972925210365581670834778097217488578314219405733999411200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 152494187049289929698956588821216613522404671564433072228865186581147862965384234311081718433823792459376043049551797633310045415549006147919372720564949079949572046847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogK : Rat) * L2.lo))) = N3.frac (3441620937749) 1099511627776 := root129_rdn_cert (3441620937749 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3441620938086 : Int)-1) * 67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000 < (211389570918313094109842542951832961496472541101551080517483940275310113621496825308276682013767018688275035639567361436411606637345830099007706303785697990509004144261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45505499806969592766188676773335956068218873305685138396772317222362538504607124826532155184583709720099245354100340445667104720312306592555263428887345441142038593535 rfl
  have hInt119 : (211389570918313094109842542951832961496472541101551080517483940275310113621496825308276682013767018688275035639567361436411606637345830099007706303785697990509004144261 : Int) * 1099511627776 ≤ (3441620938086 : Int) * 67533669569242594438079125268275590998063742997181247282998810150367848974064980261059615043324308403455193890278259365739162859438073135244666470400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22028169762273001671890448494939634929844869691496108886226492928005310469457855434527459858740598683355948536177918920072058139125766542689403041512654558857961406464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) / q11EdgeS004G000082F02LogDown)) + ((q11EdgeS004G000082F02LogK : Rat) * L2.hi))) = N3.frac (3441620938086) 1099511627776 := root129_rup_cert (3441620938086 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082F02LogPositive.lo = N3.frac (3441620937749) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G000082F02LogPositive.hi = N3.frac (1720810469043) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3441620937749 : Int) * 1099511627776 = (3441620937749 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogK : Rat) * L2.lo))) = q11EdgeS004G000082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3441620938086 : Int) * 549755813888 = (1720810469043 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082F02LogY * q11EdgeS004G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F02LogY) * q11EdgeS004G000082F02LogP6) / ((1 : Rat) - (q11EdgeS004G000082F02LogY ^ 2))))) + ((q11EdgeS004G000082F02LogUp - q11EdgeS004G000082F02LogDown) / q11EdgeS004G000082F02LogDown)) + ((q11EdgeS004G000082F02LogK : Rat) * L2.hi))) = q11EdgeS004G000082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082F02LogValue : QI := ⟨((3441620937749 : Rat) / 1099511627776), ((1720810469043 : Rat) / 549755813888)⟩
theorem q11EdgeS004G000082F02LogValue_exact : logI q11EdgeS004G000082F02LogArgument = q11EdgeS004G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082F02LogArgument q11EdgeS004G000082F02LogK q11EdgeS004G000082F02LogPositive q11EdgeS004G000082F02LogValue q11EdgeS004G000082F02LogK_exact q11EdgeS004G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02LogArgument = N3.frac (1036720214798713692395337664597222540907561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (1036720214798713692395337664597222540907561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036720214798713692395337664597222540907560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F02LogPositive.lo = N3.frac (3441620937749) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G000082F02LogPositive.hi = N3.frac (1720810469043) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G000082F02LogValue.lo = N3.frac (3441620937749) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G000082F02LogValue.hi = N3.frac (1720810469043) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3441620937749 : Int) * 1099511627776 = (3441620937749 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G000082F02LogPositive.lo = q11EdgeS004G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1720810469043 : Int) * 549755813888 = (1720810469043 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G000082F02LogPositive.hi = q11EdgeS004G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082F02AtanMagnitude : Rat := ((1011540268309696485581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082F02AtanReduced : Rat := ((116217470230000000000 : Rat) / 1011540268309696485581)
def q11EdgeS004G000082F02AtanRatio : Rat := ((116217470230000000000 : Rat) / 1011540268309696485581)
def q11EdgeS004G000082F02AtanDown : Rat := ((126324639633 : Rat) / 1099511627776)
def q11EdgeS004G000082F02AtanUp : Rat := ((63162319817 : Rat) / 549755813888)
def q11EdgeS004G000082F02AtanIndex : Nat := 0
theorem q11EdgeS004G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082F02AtanArgument = q11EdgeS004G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082F02AtanArgument = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (1011540268309696485581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011540268309696485581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082F02AtanMagnitude = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1011540268309696485581 : Int) * 116217470230000000000 = (1011540268309696485581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082F02AtanArgument = q11EdgeS004G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082F02AtanMagnitude = q11EdgeS004G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G000082F02AtanMagnitude = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (1011540268309696485581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895322798079696485580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (1011540268309696485581 : Int) = (116217470230000000000 : Int) * 1 * (1011540268309696485581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082F02AtanMagnitude) = N3.frac (116217470230000000000) (1011540268309696485581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082F02AtanReduced = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hInt14 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 1011540268309696485581 = (116217470230000000000 : Int) * 1011540268309696485581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082F02AtanMagnitude) = q11EdgeS004G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082F02AtanIndex_exact : atIdx q11EdgeS004G000082F02AtanReduced = q11EdgeS004G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G000082F02AtanReduced = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1011540268309696485581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011540268309696485580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (116217470230000000000 : Int) * 8 < (1 : Int) * 1011540268309696485581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81800506469696485580 rfl
  have hBridge13 : q11EdgeS004G000082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G000082F02AtanIndex]
theorem q11EdgeS004G000082F02AtanRatio_exact : (q11EdgeS004G000082F02AtanReduced - (q11EdgeS004G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082F02AtanReduced * ((q11EdgeS004G000082F02AtanIndex : Rat) / 4)) = q11EdgeS004G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G000082F02AtanReduced = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G000082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G000082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G000082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 1 - (0 : Int) * 1011540268309696485581) * (1011540268309696485581 : Int) = (116217470230000000000 : Int) * 1011540268309696485581 * 1 := rfl
  have hBridge16 : (q11EdgeS004G000082F02AtanReduced - ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (116217470230000000000) (1011540268309696485581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1011540268309696485581 * 1 := rfl
  have hBridge22 : (q11EdgeS004G000082F02AtanReduced * ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082F02AtanReduced * ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (116217470230000000000 : Int) * 1 * (1011540268309696485581 : Int) = (116217470230000000000 : Int) * 1011540268309696485581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F02AtanReduced - ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F02AtanReduced * ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (116217470230000000000) (1011540268309696485581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082F02AtanRatio = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hInt35 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1011540268309696485581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (116217470230000000000 : Int) * 1011540268309696485581 = (116217470230000000000 : Int) * 1011540268309696485581 := rfl
  have hBridge38 : ((q11EdgeS004G000082F02AtanReduced - ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F02AtanReduced * ((q11EdgeS004G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082F02AtanDown_exact : rdn q11EdgeS004G000082F02AtanRatio = q11EdgeS004G000082F02AtanDown := by
  have hBridge1 : q11EdgeS004G000082F02AtanRatio = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hInt2 : 0 < (1011540268309696485581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126324639633 : Int) * 1011540268309696485581 ≤ (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105582527853594368227 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 < ((126324639633 : Int)+1) * 1011540268309696485581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 905957740456102117353 rfl
  have hBridge5 : (rdn q11EdgeS004G000082F02AtanRatio) = N3.frac (126324639633) 1099511627776 := root129_rdn_cert (126324639633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126324639633 : Int) * 1099511627776 = (126324639633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082F02AtanRatio) = q11EdgeS004G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082F02AtanUp_exact : rup q11EdgeS004G000082F02AtanRatio = q11EdgeS004G000082F02AtanUp := by
  have hBridge1 : q11EdgeS004G000082F02AtanRatio = N3.frac (116217470230000000000) (1011540268309696485581) := rfl
  have hInt2 : 0 < (1011540268309696485581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126324639634 : Int)-1) * 1011540268309696485581 < (116217470230000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105582527853594368226 rfl
  have hInt4 : (116217470230000000000 : Int) * 1099511627776 ≤ (126324639634 : Int) * 1011540268309696485581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 905957740456102117354 rfl
  have hBridge5 : (rup q11EdgeS004G000082F02AtanRatio) = N3.frac (126324639634) 1099511627776 := root129_rup_cert (126324639634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F02AtanUp = N3.frac (63162319817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126324639634 : Int) * 549755813888 = (63162319817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082F02AtanRatio) = q11EdgeS004G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082F02AtanH0 : Rat := ((989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G000082F02AtanH1 : Rat := ((815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G000082F02AtanH2 : Rat := ((134777512776593297171021909994854538560861072543624811589585299535667629757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G000082F02AtanH3 : Rat := ((15913247374570420950573595086990760974877125877191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G000082F02AtanH4 : Rat := ((13154562784555255092395735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F02AtanP1 : Rat := ((15957914578407314374689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082F02AtanP2 : Rat := ((254655037691744694079522999632312291083846721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082F02AtanP3 : Rat := ((4063763338445956781344587083125199460770125867125384715232838044769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082F02AtanP4 : Rat := ((64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082F02AtanP5 : Rat := ((1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082F02AtanP6 : Rat := ((16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082F02AtanH6_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 6 0 = q11EdgeS004G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082F02AtanH5_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 5 1 = q11EdgeS004G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15957914578407314374689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH6)) = q11EdgeS004G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 5 0 q11EdgeS004G000082F02AtanH6 q11EdgeS004G000082F02AtanH5 q11EdgeS004G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3406cee0f866260b : q11EdgeS004G000082F02AtanH4 = N3.frac (13154562784555255092395735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanH4_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 4 2 = q11EdgeS004G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH4 = N3.frac (13154562784555255092395735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3406cee0f866260b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15957914578407314374689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15957914578407314374689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH5) = N3.frac (-15957914578407314374689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15957914578407314374689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13154562784555255092395735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH5)) = N3.frac (13154562784555255092395735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13154562784555255092395735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13154562784555255092395735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH5)) = q11EdgeS004G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 4 1 q11EdgeS004G000082F02AtanH5 q11EdgeS004G000082F02AtanH4 q11EdgeS004G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_560c3a6566ab4e2e : q11EdgeS004G000082F02AtanH3 = N3.frac (15913247374570420950573595086990760974877125877191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanH3_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 3 3 = q11EdgeS004G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH3 = N3.frac (15913247374570420950573595086990760974877125877191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_560c3a6566ab4e2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH4 = N3.frac (13154562784555255092395735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3406cee0f866260b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15957914578407314374689 : Int) * (13154562784555255092395735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-23324376581358735666705438984050320191161727935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH4) = N3.frac (-23324376581358735666705438984050320191161727935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-23324376581358735666705438984050320191161727935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15913247374570420950573595086990760974877125877191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH4)) = N3.frac (15913247374570420950573595086990760974877125877191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15913247374570420950573595086990760974877125877191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15913247374570420950573595086990760974877125877191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH4)) = q11EdgeS004G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 3 2 q11EdgeS004G000082F02AtanH4 q11EdgeS004G000082F02AtanH3 q11EdgeS004G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dad1ebfc55144841 : q11EdgeS004G000082F02AtanH2 = N3.frac (134777512776593297171021909994854538560861072543624811589585299535667629757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanH2_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 2 4 = q11EdgeS004G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH2 = N3.frac (134777512776593297171021909994854538560861072543624811589585299535667629757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dad1ebfc55144841
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH3 = N3.frac (15913247374570420950573595086990760974877125877191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_560c3a6566ab4e2e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15957914578407314374689 : Int) * (15913247374570420950573595086990760974877125877191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-253942242268459241378399512470037431571037503159569637155675592772818599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH3) = N3.frac (-253942242268459241378399512470037431571037503159569637155675592772818599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-253942242268459241378399512470037431571037503159569637155675592772818599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134777512776593297171021909994854538560861072543624811589585299535667629757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH3)) = N3.frac (134777512776593297171021909994854538560861072543624811589585299535667629757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134777512776593297171021909994854538560861072543624811589585299535667629757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134777512776593297171021909994854538560861072543624811589585299535667629757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH3)) = q11EdgeS004G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 2 3 q11EdgeS004G000082F02AtanH3 q11EdgeS004G000082F02AtanH2 q11EdgeS004G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_be64a496652bcf99 : q11EdgeS004G000082F02AtanH1 = N3.frac (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanH1_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 1 5 = q11EdgeS004G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH1 = N3.frac (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be64a496652bcf99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH2 = N3.frac (134777512776593297171021909994854538560861072543624811589585299535667629757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dad1ebfc55144841
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15957914578407314374689 : Int) * (134777512776593297171021909994854538560861072543624811589585299535667629757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2150768035979076252441273503657176687850500665358056687560455011240764476247134120212611224020573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH2) = N3.frac (-2150768035979076252441273503657176687850500665358056687560455011240764476247134120212611224020573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2150768035979076252441273503657176687850500665358056687560455011240764476247134120212611224020573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH2)) = N3.frac (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH2)) = q11EdgeS004G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 1 4 q11EdgeS004G000082F02AtanH2 q11EdgeS004G000082F02AtanH1 q11EdgeS004G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a07a2fc7c686d597 : q11EdgeS004G000082F02AtanH0 = N3.frac (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanH0_exact : hsum (-q11EdgeS004G000082F02AtanDown ^ 2) 0 6 = q11EdgeS004G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge8 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (-15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F02AtanH0 = N3.frac (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a07a2fc7c686d597
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F02AtanH1 = N3.frac (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_be64a496652bcf99
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15957914578407314374689 : Int) * (815902704721613152964759536364306034058489739111237146366929653977832300996805209398202569798520041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4340035222079662955117875931611893038920938260396197102187254255732993495025011229210046380279210690272364921739183214083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH1) = N3.frac (-4340035222079662955117875931611893038920938260396197102187254255732993495025011229210046380279210690272364921739183214083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4340035222079662955117875931611893038920938260396197102187254255732993495025011229210046380279210690272364921739183214083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH1)) = N3.frac (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F02AtanDown ^ 2)) * q11EdgeS004G000082F02AtanH1)) = q11EdgeS004G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F02AtanDown ^ 2) 0 5 q11EdgeS004G000082F02AtanH1 q11EdgeS004G000082F02AtanH0 q11EdgeS004G000082F02AtanH1_exact hBridge33
theorem q11EdgeS004G000082F02AtanP0_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3aa1367d91bd191d : q11EdgeS004G000082F02AtanP1 = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP1_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP1 = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3aa1367d91bd191d
  have hBridge2 : q11EdgeS004G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP0 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15957914578407314374689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15957914578407314374689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP0 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 0 q11EdgeS004G000082F02AtanP0 q11EdgeS004G000082F02AtanP1 q11EdgeS004G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5a51569f329f290 : q11EdgeS004G000082F02AtanP2 = N3.frac (254655037691744694079522999632312291083846721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP2_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP2 = N3.frac (254655037691744694079522999632312291083846721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a51569f329f290
  have hBridge2 : q11EdgeS004G000082F02AtanP1 = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3aa1367d91bd191d
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15957914578407314374689 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (254655037691744694079522999632312291083846721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP1 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (254655037691744694079522999632312291083846721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254655037691744694079522999632312291083846721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (254655037691744694079522999632312291083846721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP1 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 1 q11EdgeS004G000082F02AtanP1 q11EdgeS004G000082F02AtanP2 q11EdgeS004G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0aa7866ace6ffc87 : q11EdgeS004G000082F02AtanP3 = N3.frac (4063763338445956781344587083125199460770125867125384715232838044769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP3_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP3 = N3.frac (4063763338445956781344587083125199460770125867125384715232838044769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aa7866ace6ffc87
  have hBridge2 : q11EdgeS004G000082F02AtanP2 = N3.frac (254655037691744694079522999632312291083846721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a51569f329f290
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (254655037691744694079522999632312291083846721 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4063763338445956781344587083125199460770125867125384715232838044769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP2 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (4063763338445956781344587083125199460770125867125384715232838044769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4063763338445956781344587083125199460770125867125384715232838044769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4063763338445956781344587083125199460770125867125384715232838044769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP2 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 2 q11EdgeS004G000082F02AtanP2 q11EdgeS004G000082F02AtanP3 q11EdgeS004G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a82060528bf65d74 : q11EdgeS004G000082F02AtanP4 = N3.frac (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP4_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP4 = N3.frac (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a82060528bf65d74
  have hBridge2 : q11EdgeS004G000082F02AtanP3 = N3.frac (4063763338445956781344587083125199460770125867125384715232838044769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0aa7866ace6ffc87
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4063763338445956781344587083125199460770125867125384715232838044769 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP3 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP3 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 3 q11EdgeS004G000082F02AtanP3 q11EdgeS004G000082F02AtanP4 q11EdgeS004G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7804025bcfc5c315 : q11EdgeS004G000082F02AtanP5 = N3.frac (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP5_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP5 = N3.frac (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7804025bcfc5c315
  have hBridge2 : q11EdgeS004G000082F02AtanP4 = N3.frac (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a82060528bf65d74
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64849188221783910809259942614607807862579377764157051505012484876175863503725894622451841 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP4 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP4 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 4 q11EdgeS004G000082F02AtanP4 q11EdgeS004G000082F02AtanP5 q11EdgeS004G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36fdca7c12cad382 : q11EdgeS004G000082F02AtanP6 = N3.frac (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanP6_exact : (q11EdgeS004G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G000082F02AtanP6 = N3.frac (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36fdca7c12cad382
  have hBridge2 : q11EdgeS004G000082F02AtanP5 = N3.frac (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7804025bcfc5c315
  have hBridge3 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (126324639633 : Int) * (126324639633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15957914578407314374689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F02AtanDown ^ 2) = (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanDown) := pow_two q11EdgeS004G000082F02AtanDown
  have hBridge10 : (q11EdgeS004G000082F02AtanDown ^ 2) = N3.frac (15957914578407314374689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034857806122285374018586193120448034319803476081334434989969912828485463724323252548330768986639177356931852449 : Int) * (15957914578407314374689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F02AtanP5 * (q11EdgeS004G000082F02AtanDown ^ 2)) = N3.frac (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F02AtanP5 * (q11EdgeS004G000082F02AtanDown ^ 2)) = q11EdgeS004G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F02AtanDown ^ 2) 5 q11EdgeS004G000082F02AtanP5 q11EdgeS004G000082F02AtanP6 q11EdgeS004G000082F02AtanP5_exact hBridge19
def q11EdgeS004G000082F02AtanSeries : QI := ⟨((1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Rat) / (5005 * 2 ^ 520)), ((1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G000082F02AtanShifted : QI := ⟨((1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Rat) / (5005 * 2 ^ 520)), ((1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G000082F02AtanPositive : QI := ⟨((477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G000082F02AtanValue : QI := ⟨((1601335657097 : Rat) / 1099511627776), ((1601335657099 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e9df5ff02c0b7ea9 : q11EdgeS004G000082F02AtanSeries.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_450948873c9b85d2 : q11EdgeS004G000082F02AtanSeries.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanSeries_exact : atser q11EdgeS004G000082F02AtanRatio = q11EdgeS004G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082F02AtanRatio q11EdgeS004G000082F02AtanDown q11EdgeS004G000082F02AtanUp q11EdgeS004G000082F02AtanH0 q11EdgeS004G000082F02AtanP6 q11EdgeS004G000082F02AtanSeries
    q11EdgeS004G000082F02AtanDown_exact q11EdgeS004G000082F02AtanUp_exact q11EdgeS004G000082F02AtanH0_exact q11EdgeS004G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02AtanDown = N3.frac (126324639633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082F02AtanUp = N3.frac (63162319817) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082F02AtanH0 = N3.frac (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a07a2fc7c686d597
  have hBridge7 : q11EdgeS004G000082F02AtanP6 = N3.frac (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36fdca7c12cad382
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (126324639633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126324639633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (126324639633 : Int) * (989826167841380144062411005289547678578015791978854855337616598012416340981458848703203414632573854412550356287768601735677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (125039433951875720204045694904335367317939558797911931556536763293037918334043238597051240726154971261923230670518124259951695344286541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) = N3.frac (125039433951875720204045694904335367317939558797911931556536763293037918334043238597051240726154971261923230670518124259951695344286541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (126324639633 : Int) * (16514172470897427880920108117132311919078140489811891058129271459199700112258126600989182146669265588490641768269250166761850848263361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) = N3.frac (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat)) = N3.frac (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((125039433951875720204045694904335367317939558797911931556536763293037918334043238597051240726154971261923230670518124259951695344286541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) - ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat))) = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((125039433951875720204045694904335367317939558797911931556536763293037918334043238597051240726154971261923230670518124259951695344286541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2086146886223326757163839494360137456557696754943233245876435272212234179262677488745649616009392326702847993769510921431315962938964442202386513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1965124202268271561034170336145806537422463311799095442600787393362216215970230275259838058047470701475949296039703886062372562936436895971862227742970261711313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) + ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat))) = N3.frac (1965124202268271561034170336145806537422463311799095442600787393362216215970230275259838058047470701475949296039703886062372562936436895971862227742970261711313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63162319817 : Int) * 1099511627776 - (126324639633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G000082F02AtanUp - q11EdgeS004G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1965124202268271561034170336145806537422463311799095442600787393362216215970230275259838058047470701475949296039703886062372562936436895971862227742970261711313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) + ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F02AtanUp - q11EdgeS004G000082F02AtanDown)) = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G000082F02AtanSeries.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9df5ff02c0b7ea9
  have hBridge52 : q11EdgeS004G000082F02AtanSeries.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_450948873c9b85d2
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) - ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat))) = q11EdgeS004G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanH0) + ((q11EdgeS004G000082F02AtanDown * q11EdgeS004G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F02AtanUp - q11EdgeS004G000082F02AtanDown)) = q11EdgeS004G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c593f17d56ba2419 : q11EdgeS004G000082F02AtanShifted.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2f6374f8fbe0ae2 : q11EdgeS004G000082F02AtanShifted.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanShifted_exact : atanS q11EdgeS004G000082F02AtanReduced = q11EdgeS004G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082F02AtanReduced q11EdgeS004G000082F02AtanRatio q11EdgeS004G000082F02AtanIndex q11EdgeS004G000082F02AtanSeries q11EdgeS004G000082F02AtanShifted
    q11EdgeS004G000082F02AtanIndex_exact q11EdgeS004G000082F02AtanRatio_exact q11EdgeS004G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02AtanSeries.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9df5ff02c0b7ea9
  have hBridge5 : q11EdgeS004G000082F02AtanSeries.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_450948873c9b85d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G000082F02AtanSeries.lo) = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G000082F02AtanSeries.hi) = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G000082F02AtanShifted.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c593f17d56ba2419
  have hBridge17 : q11EdgeS004G000082F02AtanShifted.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2f6374f8fbe0ae2
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G000082F02AtanSeries.lo) = q11EdgeS004G000082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G000082F02AtanSeries.hi) = q11EdgeS004G000082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G000082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_96be54ead4fc93fd : q11EdgeS004G000082F02AtanPositive.lo = N3.frac (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_562c563133f03923 : q11EdgeS004G000082F02AtanPositive.hi = N3.frac (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F02AtanPositive_exact : atanP q11EdgeS004G000082F02AtanMagnitude = q11EdgeS004G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082F02AtanMagnitude q11EdgeS004G000082F02AtanReduced q11EdgeS004G000082F02AtanShifted q11EdgeS004G000082F02AtanPositive
    q11EdgeS004G000082F02AtanReduced_exact q11EdgeS004G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02AtanMagnitude = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (1011540268309696485581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895322798079696485580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082F02AtanShifted.lo = N3.frac (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c593f17d56ba2419
  have hBridge24 : q11EdgeS004G000082F02AtanShifted.hi = N3.frac (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2f6374f8fbe0ae2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1965124202283895912528501877263871431557578109159367176304825573972266296553155260812630984976172833521782073355358819852635203084028613090137065610928244042193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F02AtanShifted.hi) = N3.frac (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1965124202266665227931778374542790381011806005957546016099481103762891360810626854941805796381136551271622063948142693107170039526934782680399225122474424096303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F02AtanShifted.lo) = N3.frac (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082F02AtanPositive.lo = N3.frac (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96be54ead4fc93fd
  have hBridge46 : q11EdgeS004G000082F02AtanPositive.hi = N3.frac (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_562c563133f03923
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F02AtanShifted.hi) = q11EdgeS004G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F02AtanShifted.lo) = q11EdgeS004G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082F02AtanValue_exact : atanI q11EdgeS004G000082F02AtanArgument = q11EdgeS004G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082F02AtanArgument q11EdgeS004G000082F02AtanMagnitude q11EdgeS004G000082F02AtanPositive q11EdgeS004G000082F02AtanValue
    q11EdgeS004G000082F02AtanMagnitude_exact q11EdgeS004G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02AtanArgument = N3.frac (1011540268309696485581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (1011540268309696485581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011540268309696485581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F02AtanPositive.lo = N3.frac (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_96be54ead4fc93fd
  have hBridge10 : q11EdgeS004G000082F02AtanPositive.hi = N3.frac (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_562c563133f03923
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1601335657097 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134792515547729433373070031330189047696163219715207947485586037360765490707999021408144659697660501984801172976990892940109970672018034896434707006777358328901416527748661248 rfl
  have hInt13 : (477215407693792718411926351386072450510055047015254833723479296883435281926653925267417774279632600769528066284978694247286665748051077310614604648090208350970483211793999923 : Int) * 1099511627776 < ((1601335657097 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 192873884302674367815250257322253627440722649093702837941691428585657502312108901535670676544162504146002584104177870167912676708225092948203478604919179271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS004G000082F02AtanPositive.lo) = N3.frac (1601335657097) 1099511627776 := root129_rdn_cert (1601335657097 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1601335657099 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 168479764132569587305051247496756568775800984867309552111706643731034343249798724889768360666457027053616461463708049290613496013532813340835493062190883007319828135344603135 rfl
  have hInt17 : (477215407694121367640644523143645870168801444738459009535941689297574420046877478541646524464212439590983898516709967457137331482406617293332639952413409996852037482137638861 : Int) * 1099511627776 ≤ (1601335657099 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159186635717834213883269041155686106361084883941601233315570822215388649770309198054046975575365979077187295617460713817409151366710314503802692549505654592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS004G000082F02AtanPositive.hi) = N3.frac (1601335657099) 1099511627776 := root129_rup_cert (1601335657099 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082F02AtanValue.lo = N3.frac (1601335657097) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G000082F02AtanValue.hi = N3.frac (1601335657099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1601335657097 : Int) * 1099511627776 = (1601335657097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082F02AtanPositive.lo) = q11EdgeS004G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1601335657099 : Int) * 1099511627776 = (1601335657099 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082F02AtanPositive.hi) = q11EdgeS004G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082F02 : EV := ⟨⟨((3826476752843 : Rat) / 1099511627776), ((3826476753645 : Rat) / 1099511627776)⟩, ⟨((3441620937749 : Rat) / 2199023255552), ((1720810469043 : Rat) / 1099511627776)⟩, ⟨((1601335657097 : Rat) / 1099511627776), ((1601335657099 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G000082F02AtU_exact : edge q11EdgeS004G000082F02U q11EdgeS004G000082Y = q11EdgeS004G000082F02 := by
  refine q11Edge082_exact q11EdgeS004G000082F02U q11EdgeS004G000082Y q11EdgeS004G000082F02LogArgument q11EdgeS004G000082F02AtanArgument q11EdgeS004G000082F02LogValue q11EdgeS004G000082F02AtanValue q11EdgeS004G000082F02
    q11EdgeS004G000082F02LogArgument_exact q11EdgeS004G000082F02AtanArgument_exact q11EdgeS004G000082F02LogValue_exact q11EdgeS004G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F02U = N3.frac (1011540268309696485581) (212877805902500845000) := rfl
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
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (1011540268309696485581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1011540268309696485581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082F02LogValue.lo = N3.frac (3441620937749) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G000082F02LogValue.hi = N3.frac (1720810469043) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3441620937749 : Int) * (2199023255552 : Int) = (3441620937749 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) = N3.frac (3441620937749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1720810469043 : Int) * (1099511627776 : Int) = (1720810469043 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) = N3.frac (1720810469043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082F02AtanValue.lo = N3.frac (1601335657097) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G000082F02AtanValue.hi = N3.frac (1601335657099) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3441620937749 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1242597682197 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (1242597682197) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1011540268309696485581 : Int) * (1242597682197 : Int) * (468123245770484169670330941440000 : Int) = (1256937592850560343963507230901457 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (1256937592850560343963507230901457) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (1601335657097 : Int) * (365721285758190757554946048 : Int) = (290786217276418883941109375 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.lo) = N3.frac (290786217276418883941109375) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1256937592850560343963507230901457 : Int) * 365721285758190757554946048 + (290786217276418883941109375 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (1629143950964376515408127230901457 : Int) * 468123245770484169670330941440000 * 365721285758190757554946048 := rfl
  have hBridge57 : ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.lo)) = N3.frac (1629143950964376515408127230901457) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1720810469043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (621298841267 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (621298841267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1011540268309696485581 : Int) * (621298841267 : Int) * (234061622885242084835165470720000 : Int) = (628468796595724707191937473271127 : Int) * 212877805902500845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (628468796595724707191937473271127) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (1601335657099 : Int) * (365721285758190757554946048 : Int) = (290786217276782063535578125 : Int) * 42575561180500169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.hi) = N3.frac (290786217276782063535578125) (365721285758190757554946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365721285758190757554946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (234061622885242084835165470720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((628468796595724707191937473271127 : Int) * 365721285758190757554946048 + (290786217276782063535578125 : Int) * 234061622885242084835165470720000) * (234061622885242084835165470720000 : Int) = (814571975652865227854707473271127 : Int) * 234061622885242084835165470720000 * 365721285758190757554946048 := rfl
  have hBridge77 : ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.hi)) = N3.frac (814571975652865227854707473271127) (234061622885242084835165470720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3826476752843 : Int) * 468123245770484169670330941440000 ≤ (1629143950964376515408127230901457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97648233273710029650007406149632 rfl
  have hInt80 : (1629143950964376515408127230901457 : Int) * 1099511627776 < ((3826476752843 : Int)+1) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370475012496774140020323535290367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.lo))) = N3.frac (3826476752843) 1099511627776 := root129_rdn_cert (3826476752843 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (234061622885242084835165470720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3826476753645 : Int)-1) * 234061622885242084835165470720000 < (814571975652865227854707473271127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 226777459768137108420123848343551 rfl
  have hInt84 : (814571975652865227854707473271127 : Int) * 1099511627776 ≤ (3826476753645 : Int) * 234061622885242084835165470720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7284163117104976415041622376448 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.hi))) = N3.frac (3826476753645) 1099511627776 := root129_rup_cert (3826476753645 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082F02.g.lo = N3.frac (3826476752843) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3826476752843 : Int) * 1099511627776 = (3826476752843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.lo))) = q11EdgeS004G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082F02.g.hi = N3.frac (3826476753645) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3826476753645 : Int) * 1099511627776 = (3826476753645 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F02AtanValue.hi))) = q11EdgeS004G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082F02.l.lo = N3.frac (3441620937749) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3441620937749 : Int) * 2199023255552 = (3441620937749 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.lo) = q11EdgeS004G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082F02.l.hi = N3.frac (1720810469043) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1720810469043 : Int) * 1099511627776 = (1720810469043 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F02LogValue.hi) = q11EdgeS004G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082F02.a.lo = N3.frac (1601335657097) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1601335657097 : Int) * 1099511627776 = (1601335657097 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G000082F02AtanValue.lo = q11EdgeS004G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082F02.a.hi = N3.frac (1601335657099) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1601335657099 : Int) * 1099511627776 = (1601335657099 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G000082F02AtanValue.hi = q11EdgeS004G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082F02_exact : edge (q11EdgeS004G000082X + frequencyEdge 2) q11EdgeS004G000082Y = q11EdgeS004G000082F02 := by
  rw [q11EdgeS004G000082F02U_exact]
  exact q11EdgeS004G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
