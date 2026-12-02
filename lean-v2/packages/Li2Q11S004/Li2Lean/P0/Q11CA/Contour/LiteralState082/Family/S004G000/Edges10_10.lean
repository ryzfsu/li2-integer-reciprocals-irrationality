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
def q11EdgeS004G000082F01U : Rat := ((798662462407195640581 : Rat) / 212877805902500845000)
def q11EdgeS004G000082F01LogArgument : Rat := ((651368229244986126062885430552170934017561 : Rat) / 45316960245862823602998225225714025000000)
def q11EdgeS004G000082F01AtanArgument : Rat := ((798662462407195640581 : Rat) / 116217470230000000000)
theorem q11EdgeS004G000082F01U_exact : q11EdgeS004G000082X + frequencyEdge 1 = q11EdgeS004G000082F01U := by
  have hBridge1 : q11EdgeS004G000082X = N3.frac (479345753553444373081) (212877805902500845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479345753553444373081 : Int) * 2 + (3 : Int) * 212877805902500845000) * (212877805902500845000 : Int) = (798662462407195640581 : Int) * 212877805902500845000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G000082X + frequencyEdge 1) = N3.frac (798662462407195640581) (212877805902500845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G000082F01U = N3.frac (798662462407195640581) (212877805902500845000) := rfl
  have hInt9 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798662462407195640581 : Int) * 212877805902500845000 = (798662462407195640581 : Int) * 212877805902500845000 := rfl
  have hBridge12 : (q11EdgeS004G000082X + frequencyEdge 1) = q11EdgeS004G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G000082F01LogArgument_exact : q11EdgeS004G000082F01U ^ 2 + q11EdgeS004G000082Y ^ 2 = q11EdgeS004G000082F01LogArgument := by
  have hBridge1 : q11EdgeS004G000082F01U = N3.frac (798662462407195640581) (212877805902500845000) := rfl
  have hInt2 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798662462407195640581 : Int) * (798662462407195640581 : Int) * (45316960245862823602998225225714025000000 : Int) = (637861728858325189809985430552170934017561 : Int) * 212877805902500845000 * 212877805902500845000 := rfl
  have hBridge6 : (q11EdgeS004G000082F01U * q11EdgeS004G000082F01U) = N3.frac (637861728858325189809985430552170934017561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01U ^ 2) = (q11EdgeS004G000082F01U * q11EdgeS004G000082F01U) := pow_two q11EdgeS004G000082F01U
  have hBridge8 : (q11EdgeS004G000082F01U ^ 2) = N3.frac (637861728858325189809985430552170934017561) (45316960245862823602998225225714025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((637861728858325189809985430552170934017561 : Int) * 1812678409834512944119929009028561 + (540260015466437450116000000000000 : Int) * 45316960245862823602998225225714025000000) * (45316960245862823602998225225714025000000 : Int) = (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 * 1812678409834512944119929009028561 := rfl
  have hBridge21 : ((q11EdgeS004G000082F01U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G000082F01LogArgument = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := rfl
  have hInt23 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 = (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 := rfl
  have hBridge26 : ((q11EdgeS004G000082F01U ^ 2) + (q11EdgeS004G000082Y ^ 2)) = q11EdgeS004G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G000082F01AtanArgument_exact : q11EdgeS004G000082F01U / q11EdgeS004G000082Y = q11EdgeS004G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G000082F01U = N3.frac (798662462407195640581) (212877805902500845000) := rfl
  have hBridge2 : q11EdgeS004G000082Y = N3.frac (23243494046000000) (42575561180500169) := rfl
  have hInt3 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23243494046000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798662462407195640581 : Int) * 42575561180500169 * (116217470230000000000 : Int) = (798662462407195640581 : Int) * 212877805902500845000 * (23243494046000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G000082F01U / q11EdgeS004G000082Y) = N3.frac (798662462407195640581) (116217470230000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G000082F01AtanArgument = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hInt10 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798662462407195640581 : Int) * 116217470230000000000 = (798662462407195640581 : Int) * 116217470230000000000 := rfl
  have hBridge13 : (q11EdgeS004G000082F01U / q11EdgeS004G000082Y) = q11EdgeS004G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G000082F01LogK : Int := 4
def q11EdgeS004G000082F01LogDown : Rat := ((987746831061 : Rat) / 1099511627776)
def q11EdgeS004G000082F01LogUp : Rat := ((493873415531 : Rat) / 549755813888)
def q11EdgeS004G000082F01LogY : Rat := ((-111764796715 : Rat) / 2087258458837)
theorem q11EdgeS004G000082F01LogK_exact : logRed q11EdgeS004G000082F01LogArgument = q11EdgeS004G000082F01LogK := by
  have hBridge1 : q11EdgeS004G000082F01LogArgument = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := rfl
  have hInt2 : (45316960245862823602998225225714025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17617894645203928575162170959620266480041 : Int) * 651368229244986126062885430552170934017561 + (-253232714105506987664832228581661665139838 : Int) * 45316960245862823602998225225714025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G000082F01LogArgument.num = (651368229244986126062885430552170934017561 : Int) ∧ q11EdgeS004G000082F01LogArgument.den = (45316960245862823602998225225714025000000 : Nat) := N3.canonical hInt2 (17617894645203928575162170959620266480041) (-253232714105506987664832228581661665139838) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 651368229244986126062885430552170934017561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (651368229244986126062885430552170934017561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 651368229244986126062885430552170934017561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 45316960245862823602998225225714025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (45316960245862823602998225225714025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 45316960245862823602998225225714025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (362535681966902588823985801805712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (651368229244986126062885430552170934017561 : Int) * 1 * (362535681966902588823985801805712200000000 : Int) = (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G000082F01LogArgument / pow2z (3 : Int)) = N3.frac (651368229244986126062885430552170934017561) (362535681966902588823985801805712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (362535681966902588823985801805712200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362535681966902588823985801805712199999999 rfl
  have hInt41 : (4 : Int) * 362535681966902588823985801805712200000000 < (651368229244986126062885430552170934017561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503961959867348022892713084433664002052682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G000082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 135 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G000082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 651368229244986126062885430552170934017561 : Int) - (Nat.log2 45316960245862823602998225225714025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G000082F01LogArgument (3) he hBridge42
theorem q11EdgeS004G000082F01LogDown_exact : rdn (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK) = q11EdgeS004G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogArgument = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (725071363933805177647971603611424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651368229244986126062885430552170934017561 : Int) * 1 * (725071363933805177647971603611424400000000 : Int) = (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK) = N3.frac (651368229244986126062885430552170934017561) (725071363933805177647971603611424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (725071363933805177647971603611424400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987746831061 : Int) * 725071363933805177647971603611424400000000 ≤ (651368229244986126062885430552170934017561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32311760801397004113191835869498079374336 rfl
  have hInt18 : (651368229244986126062885430552170934017561 : Int) * 1099511627776 < ((987746831061 : Int)+1) * 725071363933805177647971603611424400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692759603132408173534779767741926320625663 rfl
  have hBridge19 : (rdn (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK)) = N3.frac (987746831061) 1099511627776 := root129_rdn_cert (987746831061 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F01LogDown = N3.frac (987746831061) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987746831061 : Int) * 1099511627776 = (987746831061 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK)) = q11EdgeS004G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F01LogUp_exact : rup (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK) = q11EdgeS004G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogArgument = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := rfl
  have hInt10 : (45316960245862823602998225225714025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (725071363933805177647971603611424400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (651368229244986126062885430552170934017561 : Int) * 1 * (725071363933805177647971603611424400000000 : Int) = (651368229244986126062885430552170934017561 : Int) * 45316960245862823602998225225714025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK) = N3.frac (651368229244986126062885430552170934017561) (725071363933805177647971603611424400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (725071363933805177647971603611424400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987746831062 : Int)-1) * 725071363933805177647971603611424400000000 < (651368229244986126062885430552170934017561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32311760801397004113191835869498079374335 rfl
  have hInt18 : (651368229244986126062885430552170934017561 : Int) * 1099511627776 ≤ (987746831062 : Int) * 725071363933805177647971603611424400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692759603132408173534779767741926320625664 rfl
  have hBridge19 : (rup (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK)) = N3.frac (987746831062) 1099511627776 := root129_rup_cert (987746831062 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G000082F01LogUp = N3.frac (493873415531) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987746831062 : Int) * 549755813888 = (493873415531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G000082F01LogArgument / pow2z q11EdgeS004G000082F01LogK)) = q11EdgeS004G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G000082F01LogY_exact : logCoordinate q11EdgeS004G000082F01LogDown = q11EdgeS004G000082F01LogY := by
  have hBridge1 : q11EdgeS004G000082F01LogDown = N3.frac (987746831061) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((987746831061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-111764796715 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G000082F01LogDown - (1 : Rat)) = N3.frac (-111764796715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((987746831061 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2087258458837 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G000082F01LogDown + (1 : Rat)) = N3.frac (2087258458837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111764796715 : Int) * 1099511627776 * (2087258458837 : Int) = (-111764796715 : Int) * 1099511627776 * (2087258458837 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G000082F01LogDown - (1 : Rat)) / (q11EdgeS004G000082F01LogDown + (1 : Rat))) = N3.frac (-111764796715) (2087258458837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G000082F01LogDown = ((q11EdgeS004G000082F01LogDown - (1 : Rat)) / (q11EdgeS004G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G000082F01LogDown = N3.frac (-111764796715) (2087258458837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt23 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111764796715 : Int) * 2087258458837 = (-111764796715 : Int) * 2087258458837 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G000082F01LogDown = q11EdgeS004G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G000082F01LogH0 : Rat := ((98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212 : Rat) / 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487)
def q11EdgeS004G000082F01LogH1 : Rat := ((7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581 : Rat) / 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623)
def q11EdgeS004G000082F01LogH2 : Rat := ((5220215559818910929453950110275106245545821750181530120444111345020041916192 : Rat) / 26047613092729701933259291381977753945574402522378775888009673614936509142835)
def q11EdgeS004G000082F01LogH3 : Rat := ((171205263429619849084377703777023633231093766085149 : Rat) / 1195763983968458211834720975819700615669803518444943)
def q11EdgeS004G000082F01LogH4 : Rat := ((4366868085628672739130844 : Rat) / 39209830865879475810533121)
def q11EdgeS004G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F01LogP1 : Rat := ((12491369784745274791225 : Rat) / 4356647873986608423392569)
def q11EdgeS004G000082F01LogP2 : Rat := ((156034319099247212672325181205235467337000625 : Rat) / 18980380697912035108487634536820644693171484419761)
def q11EdgeS004G000082F01LogP3 : Rat := ((1949082378979639174111931158008433343056570709110663447514569515625 : Rat) / 82690835215014926772251718672945250620871119118662780596856106714084156009)
def q11EdgeS004G000082F01LogP4 : Rat := ((24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625 : Rat) / 360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121)
def q11EdgeS004G000082F01LogP5 : Rat := ((304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625 : Rat) / 1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849)
def q11EdgeS004G000082F01LogP6 : Rat := ((3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625 : Rat) / 6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081)
theorem q11EdgeS004G000082F01LogH6_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 6 0 = q11EdgeS004G000082F01LogH6 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G000082F01LogH5_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 5 1 = q11EdgeS004G000082F01LogH5 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4356647873986608423392569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH6)) = q11EdgeS004G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 5 0 q11EdgeS004G000082F01LogH6 q11EdgeS004G000082F01LogH5 q11EdgeS004G000082F01LogH6_exact hBridge32
theorem q11EdgeS004G000082F01LogH4_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 4 2 = q11EdgeS004G000082F01LogH4 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH4 = N3.frac (4366868085628672739130844) (39209830865879475810533121) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (1 : Int) * (4356647873986608423392569 : Int) = (1135579071340479526475 : Int) * 4356647873986608423392569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH5) = N3.frac (1135579071340479526475) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39209830865879475810533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4356647873986608423392569 + (1135579071340479526475 : Int) * 9) * (39209830865879475810533121 : Int) = (4366868085628672739130844 : Int) * 9 * 4356647873986608423392569 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH5)) = N3.frac (4366868085628672739130844) (39209830865879475810533121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39209830865879475810533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39209830865879475810533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4366868085628672739130844 : Int) * 39209830865879475810533121 = (4366868085628672739130844 : Int) * 39209830865879475810533121 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH5)) = q11EdgeS004G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 4 1 q11EdgeS004G000082F01LogH5 q11EdgeS004G000082F01LogH4 q11EdgeS004G000082F01LogH5_exact hBridge32
theorem q11EdgeS004G000082F01LogH3_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 3 3 = q11EdgeS004G000082F01LogH3 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH3 = N3.frac (171205263429619849084377703777023633231093766085149) (1195763983968458211834720975819700615669803518444943) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH4 = N3.frac (4366868085628672739130844) (39209830865879475810533121) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39209830865879475810533121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170823426281208315976388710831385802238543359777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (4366868085628672739130844 : Int) * (170823426281208315976388710831385802238543359777849 : Int) = (54548164058790443998427563662547284650058043900 : Int) * 4356647873986608423392569 * 39209830865879475810533121 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH4) = N3.frac (54548164058790443998427563662547284650058043900) (170823426281208315976388710831385802238543359777849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170823426281208315976388710831385802238543359777849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1195763983968458211834720975819700615669803518444943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170823426281208315976388710831385802238543359777849 + (54548164058790443998427563662547284650058043900 : Int) * 7) * (1195763983968458211834720975819700615669803518444943 : Int) = (171205263429619849084377703777023633231093766085149 : Int) * 7 * 170823426281208315976388710831385802238543359777849 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH4)) = N3.frac (171205263429619849084377703777023633231093766085149) (1195763983968458211834720975819700615669803518444943) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1195763983968458211834720975819700615669803518444943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1195763983968458211834720975819700615669803518444943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171205263429619849084377703777023633231093766085149 : Int) * 1195763983968458211834720975819700615669803518444943 = (171205263429619849084377703777023633231093766085149 : Int) * 1195763983968458211834720975819700615669803518444943 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH4)) = q11EdgeS004G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 3 2 q11EdgeS004G000082F01LogH4 q11EdgeS004G000082F01LogH3 q11EdgeS004G000082F01LogH4_exact hBridge32
theorem q11EdgeS004G000082F01LogH2_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 2 4 = q11EdgeS004G000082F01LogH2 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH2 = N3.frac (5220215559818910929453950110275106245545821750181530120444111345020041916192) (26047613092729701933259291381977753945574402522378775888009673614936509142835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH3 = N3.frac (171205263429619849084377703777023633231093766085149) (1195763983968458211834720975819700615669803518444943) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1195763983968458211834720975819700615669803518444943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5209522618545940386651858276395550789114880504475755177601934722987301828567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (171205263429619849084377703777023633231093766085149 : Int) * (5209522618545940386651858276395550789114880504475755177601934722987301828567 : Int) = (2138588254594108560418366775911091286188249141154988568435324406548017525 : Int) * 4356647873986608423392569 * 1195763983968458211834720975819700615669803518444943 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH3) = N3.frac (2138588254594108560418366775911091286188249141154988568435324406548017525) (5209522618545940386651858276395550789114880504475755177601934722987301828567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5209522618545940386651858276395550789114880504475755177601934722987301828567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26047613092729701933259291381977753945574402522378775888009673614936509142835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5209522618545940386651858276395550789114880504475755177601934722987301828567 + (2138588254594108560418366775911091286188249141154988568435324406548017525 : Int) * 5) * (26047613092729701933259291381977753945574402522378775888009673614936509142835 : Int) = (5220215559818910929453950110275106245545821750181530120444111345020041916192 : Int) * 5 * 5209522618545940386651858276395550789114880504475755177601934722987301828567 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH3)) = N3.frac (5220215559818910929453950110275106245545821750181530120444111345020041916192) (26047613092729701933259291381977753945574402522378775888009673614936509142835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26047613092729701933259291381977753945574402522378775888009673614936509142835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26047613092729701933259291381977753945574402522378775888009673614936509142835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5220215559818910929453950110275106245545821750181530120444111345020041916192 : Int) * 26047613092729701933259291381977753945574402522378775888009673614936509142835 = (5220215559818910929453950110275106245545821750181530120444111345020041916192 : Int) * 26047613092729701933259291381977753945574402522378775888009673614936509142835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH3)) = q11EdgeS004G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 2 3 q11EdgeS004G000082F01LogH3 q11EdgeS004G000082F01LogH2 q11EdgeS004G000082F01LogH3_exact hBridge32
theorem q11EdgeS004G000082F01LogH1_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 1 5 = q11EdgeS004G000082F01LogH1 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH1 = N3.frac (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581) (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH2 = N3.frac (5220215559818910929453950110275106245545821750181530120444111345020041916192) (26047613092729701933259291381977753945574402522378775888009673614936509142835) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26047613092729701933259291381977753945574402522378775888009673614936509142835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (5220215559818910929453950110275106245545821750181530120444111345020041916192 : Int) * (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) = (13041528582755816711492392673737918690937521586426283550487811416455996930654934965011748349403040 : Int) * 4356647873986608423392569 * 26047613092729701933259291381977753945574402522378775888009673614936509142835 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH2) = N3.frac (13041528582755816711492392673737918690937521586426283550487811416455996930654934965011748349403040) (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 + (13041528582755816711492392673737918690937521586426283550487811416455996930654934965011748349403040 : Int) * 3) * (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) = (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581 : Int) * 3 * 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH2)) = N3.frac (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581) (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581 : Int) * 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 = (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581 : Int) * 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH2)) = q11EdgeS004G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 1 4 q11EdgeS004G000082F01LogH2 q11EdgeS004G000082F01LogH1 q11EdgeS004G000082F01LogH2_exact hBridge32
theorem q11EdgeS004G000082F01LogH0_exact : hsum (q11EdgeS004G000082F01LogY ^ 2) 0 6 = q11EdgeS004G000082F01LogH0 := by
  have hBridge1 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt2 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge6 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge8 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G000082F01LogH0 = N3.frac (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212) (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G000082F01LogH1 = N3.frac (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581) (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623) := rfl
  have hInt19 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12491369784745274791225 : Int) * (7578393408773862628579210337381299207958424702401369141101992789368771060446284537087313852142642581 : Int) * (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) = (94664514443270573693146019412696407315522208236246127557953528334095888500200622473247826186083942794966830972474570151725 : Int) * 4356647873986608423392569 * 22696055640573320435603153834122683867802461542444828572654514933856945190546888806366906311379718623 := rfl
  have hBridge23 : ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH1) = N3.frac (94664514443270573693146019412696407315522208236246127557953528334095888500200622473247826186083942794966830972474570151725) (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 + (94664514443270573693146019412696407315522208236246127557953528334095888500200622473247826186083942794966830972474570151725 : Int) * 1) * (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) = (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212 : Int) * 1 * 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH1)) = N3.frac (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212) (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212 : Int) * 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 = (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212 : Int) * 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G000082F01LogY ^ 2) * q11EdgeS004G000082F01LogH1)) = q11EdgeS004G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 0 5 q11EdgeS004G000082F01LogH1 q11EdgeS004G000082F01LogH0 q11EdgeS004G000082F01LogH1_exact hBridge32
theorem q11EdgeS004G000082F01LogP0_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F01LogP0 := by
  have hBridge1 : q11EdgeS004G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G000082F01LogP1_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F01LogP1 := by
  have hBridge1 : q11EdgeS004G000082F01LogP1 = N3.frac (12491369784745274791225) (4356647873986608423392569) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12491369784745274791225 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 1 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP0 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12491369784745274791225 : Int) * 4356647873986608423392569 = (12491369784745274791225 : Int) * 4356647873986608423392569 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP0 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 0 q11EdgeS004G000082F01LogP0 q11EdgeS004G000082F01LogP1 q11EdgeS004G000082F01LogP0_exact hBridge19
theorem q11EdgeS004G000082F01LogP2_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F01LogP2 := by
  have hBridge1 : q11EdgeS004G000082F01LogP2 = N3.frac (156034319099247212672325181205235467337000625) (18980380697912035108487634536820644693171484419761) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP1 = N3.frac (12491369784745274791225) (4356647873986608423392569) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18980380697912035108487634536820644693171484419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12491369784745274791225 : Int) * (12491369784745274791225 : Int) * (18980380697912035108487634536820644693171484419761 : Int) = (156034319099247212672325181205235467337000625 : Int) * 4356647873986608423392569 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP1 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (156034319099247212672325181205235467337000625) (18980380697912035108487634536820644693171484419761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18980380697912035108487634536820644693171484419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18980380697912035108487634536820644693171484419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156034319099247212672325181205235467337000625 : Int) * 18980380697912035108487634536820644693171484419761 = (156034319099247212672325181205235467337000625 : Int) * 18980380697912035108487634536820644693171484419761 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP1 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 1 q11EdgeS004G000082F01LogP1 q11EdgeS004G000082F01LogP2 q11EdgeS004G000082F01LogP1_exact hBridge19
theorem q11EdgeS004G000082F01LogP3_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F01LogP3 := by
  have hBridge1 : q11EdgeS004G000082F01LogP3 = N3.frac (1949082378979639174111931158008433343056570709110663447514569515625) (82690835215014926772251718672945250620871119118662780596856106714084156009) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP2 = N3.frac (156034319099247212672325181205235467337000625) (18980380697912035108487634536820644693171484419761) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (18980380697912035108487634536820644693171484419761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82690835215014926772251718672945250620871119118662780596856106714084156009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156034319099247212672325181205235467337000625 : Int) * (12491369784745274791225 : Int) * (82690835215014926772251718672945250620871119118662780596856106714084156009 : Int) = (1949082378979639174111931158008433343056570709110663447514569515625 : Int) * 18980380697912035108487634536820644693171484419761 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP2 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (1949082378979639174111931158008433343056570709110663447514569515625) (82690835215014926772251718672945250620871119118662780596856106714084156009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82690835215014926772251718672945250620871119118662780596856106714084156009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82690835215014926772251718672945250620871119118662780596856106714084156009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1949082378979639174111931158008433343056570709110663447514569515625 : Int) * 82690835215014926772251718672945250620871119118662780596856106714084156009 = (1949082378979639174111931158008433343056570709110663447514569515625 : Int) * 82690835215014926772251718672945250620871119118662780596856106714084156009 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP2 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 2 q11EdgeS004G000082F01LogP2 q11EdgeS004G000082F01LogP3 q11EdgeS004G000082F01LogP2_exact hBridge19
theorem q11EdgeS004G000082F01LogP4_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F01LogP4 := by
  have hBridge1 : q11EdgeS004G000082F01LogP4 = N3.frac (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625) (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP3 = N3.frac (1949082378979639174111931158008433343056570709110663447514569515625) (82690835215014926772251718672945250620871119118662780596856106714084156009) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (82690835215014926772251718672945250620871119118662780596856106714084156009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1949082378979639174111931158008433343056570709110663447514569515625 : Int) * (12491369784745274791225 : Int) * (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 : Int) = (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625 : Int) * 82690835215014926772251718672945250620871119118662780596856106714084156009 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP3 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625) (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625 : Int) * 360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 = (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625 : Int) * 360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP3 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 3 q11EdgeS004G000082F01LogP3 q11EdgeS004G000082F01LogP4 q11EdgeS004G000082F01LogP3_exact hBridge19
theorem q11EdgeS004G000082F01LogP5_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F01LogP5 := by
  have hBridge1 : q11EdgeS004G000082F01LogP5 = N3.frac (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625) (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP4 = N3.frac (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625) (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24346708736765703493798868815046774797201261204980209439073663453513300415903171250390625 : Int) * (12491369784745274791225 : Int) * (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 : Int) = (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625 : Int) * 360254851437671752946081806890836251869880341943568707502452617997729288738839504862966766847297121 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP4 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625) (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625 : Int) * 1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 = (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625 : Int) * 1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP4 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 4 q11EdgeS004G000082F01LogP4 q11EdgeS004G000082F01LogP5 q11EdgeS004G000082F01LogP4_exact hBridge19
theorem q11EdgeS004G000082F01LogP6_exact : (q11EdgeS004G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F01LogP6 := by
  have hBridge1 : q11EdgeS004G000082F01LogP6 = N3.frac (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625) (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081) := rfl
  have hBridge2 : q11EdgeS004G000082F01LogP5 = N3.frac (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625) (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849) := rfl
  have hBridge3 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hInt4 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge8 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge10 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge9.trans hBridge8
  have hInt11 : (1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (304123741872428906780751364442736372286687710208174980164084666133363528345040543887129892945325295246572265625 : Int) * (12491369784745274791225 : Int) * (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 : Int) = (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625 : Int) * 1569503532609294105541174285414773237808055340950863437493871473940676694624359414287906013148833876528844128056726766493849 * 4356647873986608423392569 := rfl
  have hBridge15 : (q11EdgeS004G000082F01LogP5 * (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625) (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625 : Int) * 6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 = (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625 : Int) * 6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 := rfl
  have hBridge19 : (q11EdgeS004G000082F01LogP5 * (q11EdgeS004G000082F01LogY ^ 2)) = q11EdgeS004G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01LogY ^ 2) 5 q11EdgeS004G000082F01LogP5 q11EdgeS004G000082F01LogP6 q11EdgeS004G000082F01LogP5_exact hBridge19
def q11EdgeS004G000082F01LogPositive : QI := ⟨((732657857335 : Rat) / 274877906944), ((2930631429343 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082F01LogPositive_exact : logPos q11EdgeS004G000082F01LogArgument q11EdgeS004G000082F01LogK = q11EdgeS004G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G000082F01LogArgument q11EdgeS004G000082F01LogK q11EdgeS004G000082F01LogDown q11EdgeS004G000082F01LogUp q11EdgeS004G000082F01LogY q11EdgeS004G000082F01LogH0 q11EdgeS004G000082F01LogP6 q11EdgeS004G000082F01LogPositive
    q11EdgeS004G000082F01LogDown_exact q11EdgeS004G000082F01LogUp_exact q11EdgeS004G000082F01LogY_exact q11EdgeS004G000082F01LogH0_exact q11EdgeS004G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01LogDown = N3.frac (987746831061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082F01LogUp = N3.frac (493873415531) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G000082F01LogY = N3.frac (-111764796715) (2087258458837) := rfl
  have hBridge7 : q11EdgeS004G000082F01LogH0 = N3.frac (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212) (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487) := rfl
  have hBridge8 : q11EdgeS004G000082F01LogP6 = N3.frac (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625) (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (987746831061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987746831060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2087258458837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087258458836 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111764796715 : Int) * 1 < (0 : Int) * 2087258458837 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111764796714 rfl
  have hBridge16 : q11EdgeS004G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G000082F01LogY) = N3.frac (111764796715) (2087258458837) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111764796715) (2087258458837))
  have hInt18 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111764796715 : Int) * (98973387068828799222787126000543410389223008688140642689671856386596727649834843722611326654562618164112146898546260859264212 : Int) * (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) = (-11061740485942660458272353133169825241684328592830717761540625859104657716468011011981448772503652046350160606578240573959025878654663580 : Int) * 2087258458837 * 98878722554385528649093979981130713981907486479904396562113902858262631761334643100138078828376534221317180067573786289112487 := rfl
  have hBridge22 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0) = N3.frac (-11061740485942660458272353133169825241684328592830717761540625859104657716468011011981448772503652046350160606578240573959025878654663580) (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11061740485942660458272353133169825241684328592830717761540625859104657716468011011981448772503652046350160606578240573959025878654663580 : Int) * (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) = (-22123480971885320916544706266339650483368657185661435523081251718209315432936022023962897545007304092700321213156481147918051757309327160 : Int) * 1 * 206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) = N3.frac (-22123480971885320916544706266339650483368657185661435523081251718209315432936022023962897545007304092700321213156481147918051757309327160) (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14272202098172724257837961599148668428236727187884949714295571094390347716143289725609913473034300187395429443170815517369708643900881759669437519692059125461797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111764796715 : Int) * (3798922120048929787079770550701448579043400087062220356078617470186082008052633307760999712330032338023195538155147505160547119140625 : Int) * (14272202098172724257837961599148668428236727187884949714295571094390347716143289725609913473034300187395429443170815517369708643900881759669437519692059125461797 : Int) = (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 2087258458837 * 6837774228556752710754117629378638250293202056527270564296472781174951165678714236134540870256561911122310624533802475857503973572663771085850808081 := rfl
  have hBridge32 : ((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) = N3.frac (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875) (14272202098172724257837961599148668428236727187884949714295571094390347716143289725609913473034300187395429443170815517369708643900881759669437519692059125461797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2087258458837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111764796715 : Int) * (-111764796715 : Int) * (4356647873986608423392569 : Int) = (12491369784745274791225 : Int) * 2087258458837 * 2087258458837 := rfl
  have hBridge37 : (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) = N3.frac (12491369784745274791225) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G000082F01LogY ^ 2) = (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogY) := pow_two q11EdgeS004G000082F01LogY
  have hBridge39 : (q11EdgeS004G000082F01LogY ^ 2) = N3.frac (12491369784745274791225) (4356647873986608423392569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4356647873986608423392569 - (12491369784745274791225 : Int) * 1) * (4356647873986608423392569 : Int) = (4344156504201863148601344 : Int) * 1 * 4356647873986608423392569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2)) = N3.frac (4344156504201863148601344) (4356647873986608423392569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14272202098172724257837961599148668428236727187884949714295571094390347716143289725609913473034300187395429443170815517369708643900881759669437519692059125461797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4356647873986608423392569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14231280876350921158053346328662098777471385988262711609620588194921406297751813858605542173349027234367665618548276435925188929103188701357433221297590472015872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4344156504201863148601344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 4356647873986608423392569 * (14231280876350921158053346328662098777471385988262711609620588194921406297751813858605542173349027234367665618548276435925188929103188701357433221297590472015872 : Int) = (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 14272202098172724257837961599148668428236727187884949714295571094390347716143289725609913473034300187395429443170815517369708643900881759669437519692059125461797 * (4344156504201863148601344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))) = N3.frac (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875) (14231280876350921158053346328662098777471385988262711609620588194921406297751813858605542173349027234367665618548276435925188929103188701357433221297590472015872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14231280876350921158053346328662098777471385988262711609620588194921406297751813858605542173349027234367665618548276435925188929103188701357433221297590472015872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * (7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 : Int) = (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 1 * 14231280876350921158053346328662098777471385988262711609620588194921406297751813858605542173349027234367665618548276435925188929103188701357433221297590472015872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2)))) = N3.frac (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875) (7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((493873415531 : Int) * 1099511627776 - (987746831061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987746831061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (987746831061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (987746831061 : Int) = (1 : Int) * 1099511627776 * (987746831061 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) / q11EdgeS004G000082F01LogDown) = N3.frac (1) (987746831061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22123480971885320916544706266339650483368657185661435523081251718209315432936022023962897545007304092700321213156481147918051757309327160 : Int) * 7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 - (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619) * (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) = (-16017977293266971171091198126169786137072904859753644654680841317313347941257936628951935247567160236506876073442665032894452952248445563125352111918764369268215 : Int) * 206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 * 7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) = N3.frac (-16017977293266971171091198126169786137072904859753644654680841317313347941257936628951935247567160236506876073442665032894452952248445563125352111918764369268215) (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16017977293266971171091198126169786137072904859753644654680841317313347941257936628951935247567160236506876073442665032894452952248445563125352111918764369268215 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) * (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Int) = (189917400238563534141141146621515793877561777358173092011022980210110527850213084818141972690325361193123699595561446591275054047720483421187073220059993300010925184001168310429 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogK : Rat) * L2.lo)) = N3.frac (189917400238563534141141146621515793877561777358173092011022980210110527850213084818141972690325361193123699595561446591275054047720483421187073220059993300010925184001168310429) (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22123480971885320916544706266339650483368657185661435523081251718209315432936022023962897545007304092700321213156481147918051757309327160 : Int) * 7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 + (424585758483385463506278789087991001092811219892922359653661596113595028852321554662346164653739543248538614276605087045107962208930838623046875 : Int) * 206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619) * (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) = (-16017977293266953338489341823980318873363763164131598756609605814574242487470899857960723450061864417967960616381848594272653334834789668590939336823542201299465 : Int) * 206385450050638050443643411231789424406521667731557664939338346022788390021550993963411642277215223441521887139994876687593730928152197619 * 7115640438175460579026673164331049388735692994131355804810294097460703148875906929302771086674513617183832809274138217962594464551594350678716610648795236007936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) = N3.frac (-16017977293266953338489341823980318873363763164131598756609605814574242487470899857960723450061864417967960616381848594272653334834789668590939336823542201299465) (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987746831061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16017977293266953338489341823980318873363763164131598756609605814574242487470899857960723450061864417967960616381848594272653334834789668590939336823542201299465 : Int) * 987746831061 + (1 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) * (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) = (-16017977293115671203733035567666523162673388396620614262184446360186601481382945459092063523999930094910247063206865072355301916128738616512682284751583320322569 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 * 987746831061 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) / q11EdgeS004G000082F01LogDown)) = N3.frac (-16017977293115671203733035567666523162673388396620614262184446360186601481382945459092063523999930094910247063206865072355301916128738616512682284751583320322569) (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16017977293115671203733035567666523162673388396620614262184446360186601481382945459092063523999930094910247063206865072355301916128738616512682284751583320322569 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656) * (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Int) = (189917400238635679587897450578172250664212319144813659094930199700464007401279986918727228688971528148908526723741215680202605790321274664225979204075226804498276694666346037091 : Int) * 149428449201684672159560136450952037163449552876758471901016176046674766126394045515358192820164785960860488994756902577214483755583481364253048823624699956166656 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) / q11EdgeS004G000082F01LogDown)) + ((q11EdgeS004G000082F01LogK : Rat) * L2.hi)) = N3.frac (189917400238635679587897450578172250664212319144813659094930199700464007401279986918727228688971528148908526723741215680202605790321274664225979204075226804498276694666346037091) (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2930631429340 : Int) * 71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 ≤ (189917400238563534141141146621515793877561777358173092011022980210110527850213084818141972690325361193123699595561446591275054047720483421187073220059993300010925184001168310429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65862896579022121541278949222098426281406488472916785047673968088890615756800025804883589279241573711283911782063822071120693731992866439027942111823408124876881685537466875904 rfl
  have hInt115 : (189917400238563534141141146621515793877561777358173092011022980210110527850213084818141972690325361193123699595561446591275054047720483421187073220059993300010925184001168310429 : Int) * 1099511627776 < ((2930631429340 : Int)+1) * 71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5390140493009220087539627805676402230522810346033139374121007214127365832705191516206247232448940834567075172986123081741132094453419459301339134182937603123118314462533124095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogK : Rat) * L2.lo))) = N3.frac (2930631429340) 1099511627776 := root129_rdn_cert (2930631429340 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2930631429343 : Int)-1) * 71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 < (189917400238635679587897450578172250664212319144813659094930199700464007401279986918727228688971528148908526723741215680202605790321274664225979204075226804498276694666346037091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2681580034609940856411947077288315959025095897569412200751448301953898669918096499819398073898439927283248790504846406858385458374242025185806519431576563439068448012281839615 rfl
  have hInt119 : (189917400238635679587897450578172250664212319144813659094930199700464007401279986918727228688971528148908526723741215680202605790321274664225979204075226804498276694666346037091 : Int) * 1099511627776 ≤ (2930631429343 : Int) * 71253037072031341628818577027774828511929298818949924421794975303017981589505217321089836511690514545850986955049945152861825826446285898329281246006345728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68571457037421400772406629950486512552904202921380512221043527001064082919587120821270438437792074618567738164545098746003440368072043873143474726574769164560931551987718160384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) / q11EdgeS004G000082F01LogDown)) + ((q11EdgeS004G000082F01LogK : Rat) * L2.hi))) = N3.frac (2930631429343) 1099511627776 := root129_rup_cert (2930631429343 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G000082F01LogPositive.lo = N3.frac (732657857335) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G000082F01LogPositive.hi = N3.frac (2930631429343) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2930631429340 : Int) * 274877906944 = (732657857335 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogK : Rat) * L2.lo))) = q11EdgeS004G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2930631429343 : Int) * 1099511627776 = (2930631429343 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G000082F01LogY * q11EdgeS004G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G000082F01LogY) * q11EdgeS004G000082F01LogP6) / ((1 : Rat) - (q11EdgeS004G000082F01LogY ^ 2))))) + ((q11EdgeS004G000082F01LogUp - q11EdgeS004G000082F01LogDown) / q11EdgeS004G000082F01LogDown)) + ((q11EdgeS004G000082F01LogK : Rat) * L2.hi))) = q11EdgeS004G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G000082F01LogValue : QI := ⟨((732657857335 : Rat) / 274877906944), ((2930631429343 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G000082F01LogValue_exact : logI q11EdgeS004G000082F01LogArgument = q11EdgeS004G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G000082F01LogArgument q11EdgeS004G000082F01LogK q11EdgeS004G000082F01LogPositive q11EdgeS004G000082F01LogValue q11EdgeS004G000082F01LogK_exact q11EdgeS004G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01LogArgument = N3.frac (651368229244986126062885430552170934017561) (45316960245862823602998225225714025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45316960245862823602998225225714025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45316960245862823602998225225714024999999 rfl
  have hInt7 : (0 : Int) * 45316960245862823602998225225714025000000 < (651368229244986126062885430552170934017561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651368229244986126062885430552170934017560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F01LogPositive.lo = N3.frac (732657857335) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G000082F01LogPositive.hi = N3.frac (2930631429343) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G000082F01LogValue.lo = N3.frac (732657857335) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G000082F01LogValue.hi = N3.frac (2930631429343) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (732657857335 : Int) * 274877906944 = (732657857335 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G000082F01LogPositive.lo = q11EdgeS004G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2930631429343 : Int) * 1099511627776 = (2930631429343 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G000082F01LogPositive.hi = q11EdgeS004G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G000082F01AtanMagnitude : Rat := ((798662462407195640581 : Rat) / 116217470230000000000)
def q11EdgeS004G000082F01AtanReduced : Rat := ((116217470230000000000 : Rat) / 798662462407195640581)
def q11EdgeS004G000082F01AtanRatio : Rat := ((-333792581487195640581 : Rat) / 3310867319858782562324)
def q11EdgeS004G000082F01AtanDown : Rat := ((-110849752997 : Rat) / 1099511627776)
def q11EdgeS004G000082F01AtanUp : Rat := ((-27712438249 : Rat) / 274877906944)
def q11EdgeS004G000082F01AtanIndex : Nat := 1
theorem q11EdgeS004G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G000082F01AtanArgument = q11EdgeS004G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G000082F01AtanArgument = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (0 : Int) * 116217470230000000000 ≤ (798662462407195640581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798662462407195640581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G000082F01AtanMagnitude = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798662462407195640581 : Int) * 116217470230000000000 = (798662462407195640581 : Int) * 116217470230000000000 := rfl
  have hBridge11 : q11EdgeS004G000082F01AtanArgument = q11EdgeS004G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G000082F01AtanMagnitude = q11EdgeS004G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G000082F01AtanMagnitude = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt5 : (1 : Int) * 116217470230000000000 < (798662462407195640581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682444992177195640580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (116217470230000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 116217470230000000000 * (798662462407195640581 : Int) = (116217470230000000000 : Int) * 1 * (798662462407195640581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G000082F01AtanMagnitude) = N3.frac (116217470230000000000) (798662462407195640581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G000082F01AtanReduced = N3.frac (116217470230000000000) (798662462407195640581) := rfl
  have hInt14 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (116217470230000000000 : Int) * 798662462407195640581 = (116217470230000000000 : Int) * 798662462407195640581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G000082F01AtanMagnitude) = q11EdgeS004G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G000082F01AtanIndex_exact : atIdx q11EdgeS004G000082F01AtanReduced = q11EdgeS004G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G000082F01AtanReduced = N3.frac (116217470230000000000) (798662462407195640581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (798662462407195640581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798662462407195640580 rfl
  have hInt12 : (1 : Int) * 798662462407195640581 ≤ (116217470230000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131077299432804359419 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G000082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (798662462407195640581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798662462407195640580 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (116217470230000000000 : Int) * 8 < (3 : Int) * 798662462407195640581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1466247625381586921742 rfl
  have hBridge25 : q11EdgeS004G000082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G000082F01AtanIndex]
theorem q11EdgeS004G000082F01AtanRatio_exact : (q11EdgeS004G000082F01AtanReduced - (q11EdgeS004G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G000082F01AtanReduced * ((q11EdgeS004G000082F01AtanIndex : Rat) / 4)) = q11EdgeS004G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G000082F01AtanReduced = N3.frac (116217470230000000000) (798662462407195640581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G000082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G000082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G000082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3194649849628782562324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((116217470230000000000 : Int) * 4 - (1 : Int) * 798662462407195640581) * (3194649849628782562324 : Int) = (-333792581487195640581 : Int) * 798662462407195640581 * 4 := rfl
  have hBridge16 : (q11EdgeS004G000082F01AtanReduced - ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-333792581487195640581) (3194649849628782562324) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116217470230000000000 : Int) * (1 : Int) * (798662462407195640581 : Int) = (29054367557500000000 : Int) * 798662462407195640581 * 4 := rfl
  have hBridge22 : (q11EdgeS004G000082F01AtanReduced * ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (29054367557500000000) (798662462407195640581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 798662462407195640581 + (29054367557500000000 : Int) * 1) * (798662462407195640581 : Int) = (827716829964695640581 : Int) * 1 * 798662462407195640581 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G000082F01AtanReduced * ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (827716829964695640581) (798662462407195640581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3194649849628782562324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (798662462407195640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3310867319858782562324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (827716829964695640581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-333792581487195640581 : Int) * 798662462407195640581 * (3310867319858782562324 : Int) = (-333792581487195640581 : Int) * 3194649849628782562324 * (827716829964695640581 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G000082F01AtanReduced - ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F01AtanReduced * ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-333792581487195640581) (3310867319858782562324) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G000082F01AtanRatio = N3.frac (-333792581487195640581) (3310867319858782562324) := rfl
  have hInt35 : (3310867319858782562324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3310867319858782562324 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-333792581487195640581 : Int) * 3310867319858782562324 = (-333792581487195640581 : Int) * 3310867319858782562324 := rfl
  have hBridge38 : ((q11EdgeS004G000082F01AtanReduced - ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G000082F01AtanReduced * ((q11EdgeS004G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G000082F01AtanDown_exact : rdn q11EdgeS004G000082F01AtanRatio = q11EdgeS004G000082F01AtanDown := by
  have hBridge1 : q11EdgeS004G000082F01AtanRatio = N3.frac (-333792581487195640581) (3310867319858782562324) := rfl
  have hInt2 : 0 < (3310867319858782562324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-110849752997 : Int) * 3310867319858782562324 ≤ (-333792581487195640581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1645838278159805907172 rfl
  have hInt4 : (-333792581487195640581 : Int) * 1099511627776 < ((-110849752997 : Int)+1) * 3310867319858782562324 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1665029041698976655151 rfl
  have hBridge5 : (rdn q11EdgeS004G000082F01AtanRatio) = N3.frac (-110849752997) 1099511627776 := root129_rdn_cert (-110849752997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110849752997 : Int) * 1099511627776 = (-110849752997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G000082F01AtanRatio) = q11EdgeS004G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G000082F01AtanUp_exact : rup q11EdgeS004G000082F01AtanRatio = q11EdgeS004G000082F01AtanUp := by
  have hBridge1 : q11EdgeS004G000082F01AtanRatio = N3.frac (-333792581487195640581) (3310867319858782562324) := rfl
  have hInt2 : 0 < (3310867319858782562324 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-110849752996 : Int)-1) * 3310867319858782562324 < (-333792581487195640581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1645838278159805907171 rfl
  have hInt4 : (-333792581487195640581 : Int) * 1099511627776 ≤ (-110849752996 : Int) * 3310867319858782562324 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1665029041698976655152 rfl
  have hBridge5 : (rup q11EdgeS004G000082F01AtanRatio) = N3.frac (-110849752996) 1099511627776 := root129_rup_cert (-110849752996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G000082F01AtanUp = N3.frac (-27712438249) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-110849752996 : Int) * 274877906944 = (-27712438249 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G000082F01AtanRatio) = q11EdgeS004G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G000082F01AtanH0 : Rat := ((8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G000082F01AtanH1 : Rat := ((2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G000082F01AtanH2 : Rat := ((1215605275200899649840206998095874246607426664518550946168733362732695645613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G000082F01AtanH3 : Rat := ((143554348595732973049348501174352916839000812903759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G000082F01AtanH4 : Rat := ((13187595006105457727429855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G000082F01AtanP1 : Rat := ((12287667739495910482009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G000082F01AtanP2 : Rat := ((150986778476248538583673785621468398712676081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G000082F01AtanP3 : Rat := ((1855275366973014671391647647008030809875299138084615449426995126729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G000082F01AtanP4 : Rat := ((22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G000082F01AtanP5 : Rat := ((280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G000082F01AtanP6 : Rat := ((3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G000082F01AtanH6_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 6 0 = q11EdgeS004G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G000082F01AtanH5_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 5 1 = q11EdgeS004G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12287667739495910482009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH6)) = q11EdgeS004G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 5 0 q11EdgeS004G000082F01AtanH6 q11EdgeS004G000082F01AtanH5 q11EdgeS004G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2177fe24d610d06d : q11EdgeS004G000082F01AtanH4 = N3.frac (13187595006105457727429855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanH4_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 4 2 = q11EdgeS004G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH4 = N3.frac (13187595006105457727429855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2177fe24d610d06d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12287667739495910482009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12287667739495910482009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH5) = N3.frac (-12287667739495910482009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12287667739495910482009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187595006105457727429855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH5)) = N3.frac (13187595006105457727429855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187595006105457727429855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187595006105457727429855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH5)) = q11EdgeS004G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 4 1 q11EdgeS004G000082F01AtanH5 q11EdgeS004G000082F01AtanH4 q11EdgeS004G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_60bad9cdb563cf0c : q11EdgeS004G000082F01AtanH3 = N3.frac (143554348595732973049348501174352916839000812903759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanH3_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 3 3 = q11EdgeS004G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH3 = N3.frac (143554348595732973049348501174352916839000812903759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60bad9cdb563cf0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH4 = N3.frac (13187595006105457727429855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2177fe24d610d06d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12287667739495910482009 : Int) * (13187595006105457727429855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-162044785718059407545185323508443158133786978695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH4) = N3.frac (-162044785718059407545185323508443158133786978695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-162044785718059407545185323508443158133786978695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143554348595732973049348501174352916839000812903759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH4)) = N3.frac (143554348595732973049348501174352916839000812903759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143554348595732973049348501174352916839000812903759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143554348595732973049348501174352916839000812903759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH4)) = q11EdgeS004G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 3 2 q11EdgeS004G000082F01AtanH4 q11EdgeS004G000082F01AtanH3 q11EdgeS004G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e401f8bdcfde0f12 : q11EdgeS004G000082F01AtanH2 = N3.frac (1215605275200899649840206998095874246607426664518550946168733362732695645613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanH2_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 2 4 = q11EdgeS004G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH2 = N3.frac (1215605275200899649840206998095874246607426664518550946168733362732695645613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e401f8bdcfde0f12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH3 = N3.frac (143554348595732973049348501174352916839000812903759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60bad9cdb563cf0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12287667739495910482009 : Int) * (143554348595732973049348501174352916839000812903759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1763948138104138112203633983793656972203935203250598361907946952617971831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH3) = N3.frac (-1763948138104138112203633983793656972203935203250598361907946952617971831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1763948138104138112203633983793656972203935203250598361907946952617971831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215605275200899649840206998095874246607426664518550946168733362732695645613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH3)) = N3.frac (1215605275200899649840206998095874246607426664518550946168733362732695645613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215605275200899649840206998095874246607426664518550946168733362732695645613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215605275200899649840206998095874246607426664518550946168733362732695645613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH3)) = q11EdgeS004G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 2 3 q11EdgeS004G000082F01AtanH3 q11EdgeS004G000082F01AtanH2 q11EdgeS004G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8073a49af92cd73e : q11EdgeS004G000082F01AtanH1 = N3.frac (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanH1_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 1 5 = q11EdgeS004G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH1 = N3.frac (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8073a49af92cd73e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH2 = N3.frac (1215605275200899649840206998095874246607426664518550946168733362732695645613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e401f8bdcfde0f12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12287667739495910482009 : Int) * (1215605275200899649840206998095874246607426664518550946168733362732695645613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14936953724047142769075469275247404781293066766242313118465984329380288738862407514046838276276517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH2) = N3.frac (-14936953724047142769075469275247404781293066766242313118465984329380288738862407514046838276276517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14936953724047142769075469275247404781293066766242313118465984329380288738862407514046838276276517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH2)) = N3.frac (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH2)) = q11EdgeS004G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 1 4 q11EdgeS004G000082F01AtanH2 q11EdgeS004G000082F01AtanH1 q11EdgeS004G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0a308a147ba1096 : q11EdgeS004G000082F01AtanH0 = N3.frac (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanH0_exact : hsum (-q11EdgeS004G000082F01AtanDown ^ 2) 0 6 = q11EdgeS004G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge8 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (-12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G000082F01AtanH0 = N3.frac (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0a308a147ba1096
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G000082F01AtanH1 = N3.frac (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8073a49af92cd73e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12287667739495910482009 : Int) * (2452128072764604002397174601350585287584830656555691636170367072705283494537777427762474372135468763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30130935012821905155878536009788566115039662056698018228971917962114196044548769901256580420164528901005546809904492984867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH1) = N3.frac (-30130935012821905155878536009788566115039662056698018228971917962114196044548769901256580420164528901005546809904492984867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30130935012821905155878536009788566115039662056698018228971917962114196044548769901256580420164528901005546809904492984867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH1)) = N3.frac (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G000082F01AtanDown ^ 2)) * q11EdgeS004G000082F01AtanH1)) = q11EdgeS004G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G000082F01AtanDown ^ 2) 0 5 q11EdgeS004G000082F01AtanH1 q11EdgeS004G000082F01AtanH0 q11EdgeS004G000082F01AtanH1_exact hBridge33
theorem q11EdgeS004G000082F01AtanP0_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84b539a9001dfc50 : q11EdgeS004G000082F01AtanP1 = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP1_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP1 = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84b539a9001dfc50
  have hBridge2 : q11EdgeS004G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP0 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12287667739495910482009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12287667739495910482009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP0 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 0 q11EdgeS004G000082F01AtanP0 q11EdgeS004G000082F01AtanP1 q11EdgeS004G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea5e4469a8149587 : q11EdgeS004G000082F01AtanP2 = N3.frac (150986778476248538583673785621468398712676081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP2_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP2 = N3.frac (150986778476248538583673785621468398712676081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea5e4469a8149587
  have hBridge2 : q11EdgeS004G000082F01AtanP1 = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84b539a9001dfc50
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12287667739495910482009 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (150986778476248538583673785621468398712676081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP1 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (150986778476248538583673785621468398712676081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150986778476248538583673785621468398712676081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (150986778476248538583673785621468398712676081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP1 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 1 q11EdgeS004G000082F01AtanP1 q11EdgeS004G000082F01AtanP2 q11EdgeS004G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2b4561a1d36a7ca3 : q11EdgeS004G000082F01AtanP3 = N3.frac (1855275366973014671391647647008030809875299138084615449426995126729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP3_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP3 = N3.frac (1855275366973014671391647647008030809875299138084615449426995126729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b4561a1d36a7ca3
  have hBridge2 : q11EdgeS004G000082F01AtanP2 = N3.frac (150986778476248538583673785621468398712676081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea5e4469a8149587
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150986778476248538583673785621468398712676081 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1855275366973014671391647647008030809875299138084615449426995126729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP2 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (1855275366973014671391647647008030809875299138084615449426995126729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1855275366973014671391647647008030809875299138084615449426995126729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1855275366973014671391647647008030809875299138084615449426995126729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP2 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 2 q11EdgeS004G000082F01AtanP2 q11EdgeS004G000082F01AtanP3 q11EdgeS004G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae3aede8a5366454 : q11EdgeS004G000082F01AtanP4 = N3.frac (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP4_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP4 = N3.frac (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae3aede8a5366454
  have hBridge2 : q11EdgeS004G000082F01AtanP3 = N3.frac (1855275366973014671391647647008030809875299138084615449426995126729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b4561a1d36a7ca3
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1855275366973014671391647647008030809875299138084615449426995126729 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP3 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP3 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 3 q11EdgeS004G000082F01AtanP3 q11EdgeS004G000082F01AtanP4 q11EdgeS004G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4385906a43634746 : q11EdgeS004G000082F01AtanP5 = N3.frac (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP5_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP5 = N3.frac (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4385906a43634746
  have hBridge2 : q11EdgeS004G000082F01AtanP4 = N3.frac (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae3aede8a5366454
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22797007274635748962727847091181500783867199077636017742895677950970899211883672429518561 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP4 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP4 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 4 q11EdgeS004G000082F01AtanP4 q11EdgeS004G000082F01AtanP5 q11EdgeS004G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb4bf9da6b61ad3b : q11EdgeS004G000082F01AtanP6 = N3.frac (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanP6_exact : (q11EdgeS004G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G000082F01AtanP6 = N3.frac (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb4bf9da6b61ad3b
  have hBridge2 : q11EdgeS004G000082F01AtanP5 = N3.frac (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4385906a43634746
  have hBridge3 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-110849752997 : Int) * (-110849752997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12287667739495910482009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G000082F01AtanDown ^ 2) = (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanDown) := pow_two q11EdgeS004G000082F01AtanDown
  have hBridge10 : (q11EdgeS004G000082F01AtanDown ^ 2) = N3.frac (12287667739495910482009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (280122050845595280371340973847245007002002860393590245629446056171817413861752339230736363516763192665322069049 : Int) * (12287667739495910482009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G000082F01AtanP5 * (q11EdgeS004G000082F01AtanDown ^ 2)) = N3.frac (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G000082F01AtanP5 * (q11EdgeS004G000082F01AtanDown ^ 2)) = q11EdgeS004G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G000082F01AtanDown ^ 2) 5 q11EdgeS004G000082F01AtanP5 q11EdgeS004G000082F01AtanP6 q11EdgeS004G000082F01AtanP5_exact hBridge19
def q11EdgeS004G000082F01AtanSeries : QI := ⟨((-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133 : Rat) / (45045 * 2 ^ 520)), ((-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G000082F01AtanShifted : QI := ⟨((2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082F01AtanPositive : QI := ⟨((21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G000082F01AtanValue : QI := ⟨((784114200479 : Rat) / 549755813888), ((24503568765 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_c51c8b79d6be4d29 : q11EdgeS004G000082F01AtanSeries.lo = N3.frac (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b792e4fe67ddbf58 : q11EdgeS004G000082F01AtanSeries.hi = N3.frac (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanSeries_exact : atser q11EdgeS004G000082F01AtanRatio = q11EdgeS004G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G000082F01AtanRatio q11EdgeS004G000082F01AtanDown q11EdgeS004G000082F01AtanUp q11EdgeS004G000082F01AtanH0 q11EdgeS004G000082F01AtanP6 q11EdgeS004G000082F01AtanSeries
    q11EdgeS004G000082F01AtanDown_exact q11EdgeS004G000082F01AtanUp_exact q11EdgeS004G000082F01AtanH0_exact q11EdgeS004G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01AtanDown = N3.frac (-110849752997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G000082F01AtanUp = N3.frac (-27712438249) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G000082F01AtanH0 = N3.frac (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b0a308a147ba1096
  have hBridge7 : q11EdgeS004G000082F01AtanP6 = N3.frac (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cb4bf9da6b61ad3b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-110849752997 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110849752996 rfl
  have hBridge11 : q11EdgeS004G000082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-110849752997 : Int) * (8917364892558316358001881394980647578437390910096561453729262752451229814243805969490464568695513057024398944075665571562973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-988487695724208811702693177094894579664890965613336870564920020620131181197808084055212115386677760873342998753175145086132384280980081 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) = N3.frac (-988487695724208811702693177094894579664890965613336870564920020620131181197808084055212115386677760873342998753175145086132384280980081) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G000082F01AtanDown) = N3.frac (110849752997) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-110849752997) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (110849752997 : Int) * (3442046687296854258125775186035122385417618390603121522132212127027361976627295687803024731836405418515921289124297310892314770239441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) = N3.frac (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat)) = N3.frac (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-988487695724208811702693177094894579664890965613336870564920020620131181197808084055212115386677760873342998753175145086132384280980081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) - (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat))) = N3.frac (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-988487695724208811702693177094894579664890965613336870564920020620131181197808084055212115386677760873342998753175145086132384280980081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (381550025090998392128349859531145040190208433290360686585530383058191062969645414121048517113547702854842285211322179343604409946616841397354677 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15535107870519426990946437477527449780198246130263948678093838898727269112995944405228329414453347333404640854018098551352728357628404754813464297711908453887523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) + (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat))) = N3.frac (-15535107870519426990946437477527449780198246130263948678093838898727269112995944405228329414453347333404640854018098551352728357628404754813464297711908453887523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-27712438249 : Int) * 1099511627776 - (-110849752997 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G000082F01AtanUp - q11EdgeS004G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-15535107870519426990946437477527449780198246130263948678093838898727269112995944405228329414453347333404640854018098551352728357628404754813464297711908453887523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) + (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F01AtanUp - q11EdgeS004G000082F01AtanDown)) = N3.frac (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G000082F01AtanSeries.lo = N3.frac (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51c8b79d6be4d29
  have hBridge53 : q11EdgeS004G000082F01AtanSeries.hi = N3.frac (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b792e4fe67ddbf58
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) - (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat))) = q11EdgeS004G000082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G000082F01AtanDown * q11EdgeS004G000082F01AtanH0) + (((-q11EdgeS004G000082F01AtanDown) * q11EdgeS004G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G000082F01AtanUp - q11EdgeS004G000082F01AtanDown)) = q11EdgeS004G000082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ecf15e219454622c : q11EdgeS004G000082F01AtanShifted.lo = N3.frac (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aa6807cf6fa28a0 : q11EdgeS004G000082F01AtanShifted.hi = N3.frac (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanShifted_exact : atanS q11EdgeS004G000082F01AtanReduced = q11EdgeS004G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G000082F01AtanReduced q11EdgeS004G000082F01AtanRatio q11EdgeS004G000082F01AtanIndex q11EdgeS004G000082F01AtanSeries q11EdgeS004G000082F01AtanShifted
    q11EdgeS004G000082F01AtanIndex_exact q11EdgeS004G000082F01AtanRatio_exact q11EdgeS004G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G000082F01AtanSeries.lo = N3.frac (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c51c8b79d6be4d29
  have hBridge9 : q11EdgeS004G000082F01AtanSeries.hi = N3.frac (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b792e4fe67ddbf58
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15535107870522071132620318096384899244724796965392466822536541098285306838550537669294709057173206199628237739598882608389242820331255933374394352422792121799133 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G000082F01AtanSeries.lo) = N3.frac (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-15535107870378807827497453607464865732982212954021503074757495273236818387749619535253193072095028144992145858177204147240364596300079300748990756900286612909603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G000082F01AtanSeries.hi) = N3.frac (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G000082F01AtanShifted.lo = N3.frac (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecf15e219454622c
  have hBridge21 : q11EdgeS004G000082F01AtanShifted.hi = N3.frac (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aa6807cf6fa28a0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G000082F01AtanSeries.lo) = q11EdgeS004G000082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G000082F01AtanSeries.hi) = q11EdgeS004G000082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G000082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a16842c1fe82d3ac : q11EdgeS004G000082F01AtanPositive.lo = N3.frac (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0716290de1692b8 : q11EdgeS004G000082F01AtanPositive.hi = N3.frac (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G000082F01AtanPositive_exact : atanP q11EdgeS004G000082F01AtanMagnitude = q11EdgeS004G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G000082F01AtanMagnitude q11EdgeS004G000082F01AtanReduced q11EdgeS004G000082F01AtanShifted q11EdgeS004G000082F01AtanPositive
    q11EdgeS004G000082F01AtanReduced_exact q11EdgeS004G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01AtanMagnitude = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (1 : Int) * 116217470230000000000 < (798662462407195640581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682444992177195640580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G000082F01AtanShifted.lo = N3.frac (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecf15e219454622c
  have hBridge24 : q11EdgeS004G000082F01AtanShifted.hi = N3.frac (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9aa6807cf6fa28a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2130664108554413596394668251422045563612673828098164304509897403957054457863653696039587144840338112788528729420153607380662073700817480739729184736696110798894323235370035533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F01AtanShifted.hi) = N3.frac (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2130664108540750942907263494921742597842529963193227980843234468877151461517457355425217869005842046551655810296001072745325146632316400429319089953680597845129656000532190899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F01AtanShifted.lo) = N3.frac (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G000082F01AtanPositive.lo = N3.frac (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16842c1fe82d3ac
  have hBridge46 : q11EdgeS004G000082F01AtanPositive.hi = N3.frac (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0716290de1692b8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G000082F01AtanShifted.hi) = q11EdgeS004G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G000082F01AtanShifted.lo) = q11EdgeS004G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G000082F01AtanValue_exact : atanI q11EdgeS004G000082F01AtanArgument = q11EdgeS004G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G000082F01AtanArgument q11EdgeS004G000082F01AtanMagnitude q11EdgeS004G000082F01AtanPositive q11EdgeS004G000082F01AtanValue
    q11EdgeS004G000082F01AtanMagnitude_exact q11EdgeS004G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01AtanArgument = N3.frac (798662462407195640581) (116217470230000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (116217470230000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116217470229999999999 rfl
  have hInt7 : (0 : Int) * 116217470230000000000 ≤ (798662462407195640581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798662462407195640581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G000082F01AtanPositive.lo = N3.frac (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a16842c1fe82d3ac
  have hBridge10 : q11EdgeS004G000082F01AtanPositive.hi = N3.frac (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0716290de1692b8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1568228400958 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5745946679980453183091897905381402827242050596240491070461018508368064172881198666449912115107089823364272626751933569442383583982027803321406962691137142472957197164899991552 rfl
  have hInt13 : (21030708869906083333578300376443352893316758985833762253377884922715562696321047956569018802859549238698148096577699487029567141758914614667374587241918833344590596496775976627 : Int) * 1099511627776 < ((1568228400958 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8999041313287717870382515083978517553917813500160494273766467459220970513023657866021778015774945452521896441900660770418635548128912949687311389835207049527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G000082F01AtanPositive.lo) = N3.frac (1568228400958) 1099511627776 := root129_rdn_cert (1568228400958 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1568228400960 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6023205143449557813109828272593055640894584365315464979427422572774562289296134030866200992406387727947762615642137448665562608714560261076417067614751475613317128443444330495 rfl
  have hInt17 : (21030708869919745987139430072909996714354274915685498178950347178277470619388381727021333252123569587597379466356262198044334914170678666677089777685489050063398855494245542221 : Int) * 1099511627776 ≤ (1568228400960 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8721782849818613240364584716766864740265279731085520364800063394814472396608722501605489138475647547938406453010456891195456523396380491932301284911592716386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G000082F01AtanPositive.hi) = N3.frac (1568228400960) 1099511627776 := root129_rup_cert (1568228400960 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G000082F01AtanValue.lo = N3.frac (784114200479) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G000082F01AtanValue.hi = N3.frac (24503568765) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1568228400958 : Int) * 549755813888 = (784114200479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G000082F01AtanPositive.lo) = q11EdgeS004G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1568228400960 : Int) * 17179869184 = (24503568765 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G000082F01AtanPositive.hi) = q11EdgeS004G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G000082F01 : EV := ⟨⟨((278569158659 : Rat) / 137438953472), ((69642289665 : Rat) / 34359738368)⟩, ⟨((732657857335 : Rat) / 549755813888), ((2930631429343 : Rat) / 2199023255552)⟩, ⟨((784114200479 : Rat) / 549755813888), ((24503568765 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS004G000082F01AtU_exact : edge q11EdgeS004G000082F01U q11EdgeS004G000082Y = q11EdgeS004G000082F01 := by
  refine q11Edge082_exact q11EdgeS004G000082F01U q11EdgeS004G000082Y q11EdgeS004G000082F01LogArgument q11EdgeS004G000082F01AtanArgument q11EdgeS004G000082F01LogValue q11EdgeS004G000082F01AtanValue q11EdgeS004G000082F01
    q11EdgeS004G000082F01LogArgument_exact q11EdgeS004G000082F01AtanArgument_exact q11EdgeS004G000082F01LogValue_exact q11EdgeS004G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G000082F01U = N3.frac (798662462407195640581) (212877805902500845000) := rfl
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
  have hInt18 : (0 : Int) * 212877805902500845000 ≤ (798662462407195640581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798662462407195640581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42575561180500169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42575561180500168 rfl
  have hInt22 : (0 : Int) * 42575561180500169 ≤ (23243494046000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23243494046000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G000082F01LogValue.lo = N3.frac (732657857335) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G000082F01LogValue.hi = N3.frac (2930631429343) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (732657857335 : Int) * (549755813888 : Int) = (732657857335 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) = N3.frac (732657857335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2930631429343 : Int) * (2199023255552 : Int) = (2930631429343 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) = N3.frac (2930631429343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G000082F01AtanValue.lo = N3.frac (784114200479) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G000082F01AtanValue.hi = N3.frac (24503568765) (17179869184) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((732657857335 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182902043447 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (182902043447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798662462407195640581 : Int) * (182902043447 : Int) * (117030811442621042417582735360000 : Int) = (146076996398688901258975058322707 : Int) * 212877805902500845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (146076996398688901258975058322707) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23243494046000000 : Int) * (784114200479 : Int) * (182860642879095378777473024 : Int) = (142387138673575678500265625 : Int) * 42575561180500169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.lo) = N3.frac (142387138673575678500265625) (182860642879095378777473024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (182860642879095378777473024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (117030811442621042417582735360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((146076996398688901258975058322707 : Int) * 182860642879095378777473024 + (142387138673575678500265625 : Int) * 117030811442621042417582735360000) * (117030811442621042417582735360000 : Int) = (237204765149777335499145058322707 : Int) * 117030811442621042417582735360000 * 182860642879095378777473024 := rfl
  have hBridge57 : ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.lo)) = N3.frac (237204765149777335499145058322707) (117030811442621042417582735360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2930631429343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (731608173791 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (731608173791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (212877805902500845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798662462407195640581 : Int) * (731608173791 : Int) * (468123245770484169670330941440000 : Int) = (584307985597151592423121820212571 : Int) * 212877805902500845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (584307985597151592423121820212571) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42575561180500169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5714395089971730586796032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23243494046000000 : Int) * (24503568765 : Int) * (5714395089971730586796032 : Int) = (4449598083554914634296875 : Int) * 42575561180500169 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.hi) = N3.frac (4449598083554914634296875) (5714395089971730586796032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5714395089971730586796032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (468123245770484169670330941440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((584307985597151592423121820212571 : Int) * 5714395089971730586796032 + (4449598083554914634296875 : Int) * 468123245770484169670330941440000) * (468123245770484169670330941440000 : Int) = (948819060601970199264721820212571 : Int) * 468123245770484169670330941440000 * 5714395089971730586796032 := rfl
  have hBridge77 : ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.hi)) = N3.frac (948819060601970199264721820212571) (468123245770484169670330941440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (117030811442621042417582735360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2228553269272 : Int) * 117030811442621042417582735360000 ≤ (237204765149777335499145058322707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47363878332461030673634014789632 rfl
  have hInt80 : (237204765149777335499145058322707 : Int) * 1099511627776 < ((2228553269272 : Int)+1) * 117030811442621042417582735360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69666933110160011743948720570367 rfl
  have hBridge81 : (rdn ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.lo))) = N3.frac (2228553269272) 1099511627776 := root129_rdn_cert (2228553269272 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (468123245770484169670330941440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2228553269280 : Int)-1) * 468123245770484169670330941440000 < (948819060601970199264721820212571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58138624665611677767658526212095 rfl
  have hInt84 : (948819060601970199264721820212571 : Int) * 1099511627776 ≤ (2228553269280 : Int) * 468123245770484169670330941440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409984621104872491902672415227904 rfl
  have hBridge85 : (rup ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.hi))) = N3.frac (2228553269280) 1099511627776 := root129_rup_cert (2228553269280 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G000082F01.g.lo = N3.frac (278569158659) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2228553269272 : Int) * 137438953472 = (278569158659 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.lo))) = q11EdgeS004G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G000082F01.g.hi = N3.frac (69642289665) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2228553269280 : Int) * 34359738368 = (69642289665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G000082Y * q11EdgeS004G000082F01AtanValue.hi))) = q11EdgeS004G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G000082F01.l.lo = N3.frac (732657857335) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (732657857335 : Int) * 549755813888 = (732657857335 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.lo) = q11EdgeS004G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G000082F01.l.hi = N3.frac (2930631429343) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2930631429343 : Int) * 2199023255552 = (2930631429343 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G000082F01LogValue.hi) = q11EdgeS004G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G000082F01.a.lo = N3.frac (784114200479) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (784114200479 : Int) * 549755813888 = (784114200479 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G000082F01AtanValue.lo = q11EdgeS004G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G000082F01.a.hi = N3.frac (24503568765) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (24503568765 : Int) * 17179869184 = (24503568765 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS004G000082F01AtanValue.hi = q11EdgeS004G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G000082F01_exact : edge (q11EdgeS004G000082X + frequencyEdge 1) q11EdgeS004G000082Y = q11EdgeS004G000082F01 := by
  rw [q11EdgeS004G000082F01U_exact]
  exact q11EdgeS004G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
