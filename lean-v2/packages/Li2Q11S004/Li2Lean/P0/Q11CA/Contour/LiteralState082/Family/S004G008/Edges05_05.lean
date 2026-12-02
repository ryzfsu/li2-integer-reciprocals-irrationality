/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082P05U : Rat := ((56053305446582664877 : Rat) / 42736911874187802500)
def q11EdgeS004G008082P05LogArgument : Rat := ((3894667712012435058025504163642889425129 : Rat) / 1826443636542094389660469039779006250000)
def q11EdgeS004G008082P05AtanArgument : Rat := ((56053305446582664877 : Rat) / 27435281309375000000)
theorem q11EdgeS004G008082P05U_exact : q11EdgeS004G008082X - pinnedEdge 5 = q11EdgeS004G008082P05U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (28 : Int) * 85473823748375605000) * (42736911874187802500 : Int) = (56053305446582664877 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 5) = N3.frac (56053305446582664877) (42736911874187802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P05U = N3.frac (56053305446582664877) (42736911874187802500) := rfl
  have hInt9 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (56053305446582664877 : Int) * 42736911874187802500 = (56053305446582664877 : Int) * 42736911874187802500 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 5) = q11EdgeS004G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P05LogArgument_exact : q11EdgeS004G008082P05U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P05LogArgument := by
  have hBridge1 : q11EdgeS004G008082P05U = N3.frac (56053305446582664877) (42736911874187802500) := rfl
  have hInt2 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (56053305446582664877 : Int) * (56053305446582664877 : Int) * (1826443636542094389660469039779006250000 : Int) = (3141973051487893843562613538642889425129 : Int) * 42736911874187802500 * 42736911874187802500 := rfl
  have hBridge6 : (q11EdgeS004G008082P05U * q11EdgeS004G008082P05U) = N3.frac (3141973051487893843562613538642889425129) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05U ^ 2) = (q11EdgeS004G008082P05U * q11EdgeS004G008082P05U) := pow_two q11EdgeS004G008082P05U
  have hBridge8 : (q11EdgeS004G008082P05U ^ 2) = N3.frac (3141973051487893843562613538642889425129) (1826443636542094389660469039779006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3141973051487893843562613538642889425129 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 1826443636542094389660469039779006250000) * (1826443636542094389660469039779006250000 : Int) = (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P05U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P05LogArgument = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := rfl
  have hInt23 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 = (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 := rfl
  have hBridge26 : ((q11EdgeS004G008082P05U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P05AtanArgument_exact : q11EdgeS004G008082P05U / q11EdgeS004G008082Y = q11EdgeS004G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P05U = N3.frac (56053305446582664877) (42736911874187802500) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (56053305446582664877 : Int) * 17094764749675121 * (27435281309375000000 : Int) = (56053305446582664877 : Int) * 42736911874187802500 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P05U / q11EdgeS004G008082Y) = N3.frac (56053305446582664877) (27435281309375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P05AtanArgument = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hInt10 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56053305446582664877 : Int) * 27435281309375000000 = (56053305446582664877 : Int) * 27435281309375000000 := rfl
  have hBridge13 : (q11EdgeS004G008082P05U / q11EdgeS004G008082Y) = q11EdgeS004G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P05LogK : Int := 1
def q11EdgeS004G008082P05LogDown : Rat := ((586143523677 : Rat) / 549755813888)
def q11EdgeS004G008082P05LogUp : Rat := ((1172287047355 : Rat) / 1099511627776)
def q11EdgeS004G008082P05LogY : Rat := ((36387709789 : Rat) / 1135899337565)
theorem q11EdgeS004G008082P05LogK_exact : logRed q11EdgeS004G008082P05LogArgument = q11EdgeS004G008082P05LogK := by
  have hBridge1 : q11EdgeS004G008082P05LogArgument = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := rfl
  have hInt2 : (1826443636542094389660469039779006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (56635527063804833468169235657710200969 : Int) * 3894667712012435058025504163642889425129 + (-120768335904311080257721734619259912715 : Int) * 1826443636542094389660469039779006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P05LogArgument.num = (3894667712012435058025504163642889425129 : Int) ∧ q11EdgeS004G008082P05LogArgument.den = (1826443636542094389660469039779006250000 : Nat) := N3.canonical hInt2 (56635527063804833468169235657710200969) (-120768335904311080257721734619259912715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3894667712012435058025504163642889425129 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3894667712012435058025504163642889425129 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3894667712012435058025504163642889425129 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1826443636542094389660469039779006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1826443636542094389660469039779006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1826443636542094389660469039779006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3894667712012435058025504163642889425129 : Int) * 1 * (3652887273084188779320938079558012500000 : Int) = (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P05LogArgument / pow2z (1 : Int)) = N3.frac (3894667712012435058025504163642889425129) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3652887273084188779320938079558012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652887273084188779320938079558012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3894667712012435058025504163642889425129 : Int) * 3 ≤ (4 : Int) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2927545956299449943207239827303381724613 rfl
  have hBridge42 : (q11EdgeS004G008082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3652887273084188779320938079558012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3652887273084188779320938079558012499999 rfl
  have hInt45 : (2 : Int) * 3652887273084188779320938079558012500000 ≤ (3894667712012435058025504163642889425129 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4378228589868927615434636331812643275387 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G008082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3894667712012435058025504163642889425129 : Int) - (Nat.log2 1826443636542094389660469039779006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G008082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G008082P05LogDown_exact : rdn (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK) = q11EdgeS004G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogArgument = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := rfl
  have hInt10 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3894667712012435058025504163642889425129 : Int) * 1 * (3652887273084188779320938079558012500000 : Int) = (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK) = N3.frac (3894667712012435058025504163642889425129) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3652887273084188779320938079558012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1172287047354 : Int) * 3652887273084188779320938079558012500000 ≤ (3894667712012435058025504163642889425129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553718230631101055533210813939743783104 rfl
  have hInt18 : (3894667712012435058025504163642889425129 : Int) * 1099511627776 < ((1172287047354 : Int)+1) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3099169042453087723787727265618268716895 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK)) = N3.frac (1172287047354) 1099511627776 := root129_rdn_cert (1172287047354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P05LogDown = N3.frac (586143523677) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172287047354 : Int) * 549755813888 = (586143523677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK)) = q11EdgeS004G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P05LogUp_exact : rup (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK) = q11EdgeS004G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogArgument = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := rfl
  have hInt10 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3652887273084188779320938079558012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3894667712012435058025504163642889425129 : Int) * 1 * (3652887273084188779320938079558012500000 : Int) = (3894667712012435058025504163642889425129 : Int) * 1826443636542094389660469039779006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK) = N3.frac (3894667712012435058025504163642889425129) (3652887273084188779320938079558012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3652887273084188779320938079558012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1172287047355 : Int)-1) * 3652887273084188779320938079558012500000 < (3894667712012435058025504163642889425129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553718230631101055533210813939743783103 rfl
  have hInt18 : (3894667712012435058025504163642889425129 : Int) * 1099511627776 ≤ (1172287047355 : Int) * 3652887273084188779320938079558012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3099169042453087723787727265618268716896 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK)) = N3.frac (1172287047355) 1099511627776 := root129_rup_cert (1172287047355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P05LogUp = N3.frac (1172287047355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1172287047355 : Int) * 1099511627776 = (1172287047355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P05LogArgument / pow2z q11EdgeS004G008082P05LogK)) = q11EdgeS004G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P05LogY_exact : logCoordinate q11EdgeS004G008082P05LogDown = q11EdgeS004G008082P05LogY := by
  have hBridge1 : q11EdgeS004G008082P05LogDown = N3.frac (586143523677) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((586143523677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (36387709789 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P05LogDown - (1 : Rat)) = N3.frac (36387709789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((586143523677 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1135899337565 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P05LogDown + (1 : Rat)) = N3.frac (1135899337565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36387709789 : Int) * 549755813888 * (1135899337565 : Int) = (36387709789 : Int) * 549755813888 * (1135899337565 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P05LogDown - (1 : Rat)) / (q11EdgeS004G008082P05LogDown + (1 : Rat))) = N3.frac (36387709789) (1135899337565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P05LogDown = ((q11EdgeS004G008082P05LogDown - (1 : Rat)) / (q11EdgeS004G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P05LogDown = N3.frac (36387709789) (1135899337565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt23 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36387709789 : Int) * 1135899337565 = (36387709789 : Int) * 1135899337565 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P05LogDown = q11EdgeS004G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P05LogH0 : Rat := ((2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188 : Rat) / 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125)
def q11EdgeS004G008082P05LogH1 : Rat := ((640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503 : Rat) / 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125)
def q11EdgeS004G008082P05LogH2 : Rat := ((297934489958290235546845847965135793508603593133833476502042598473281004768 : Rat) / 1488580454378744215697391750044992779115689979378655926955693838668338078125)
def q11EdgeS004G008082P05LogH3 : Rat := ((164945839256939372744176076833426544588866917885983 : Rat) / 1153699274962058609596856178668656797117619476733125)
def q11EdgeS004G008082P05LogH4 : Rat := ((14204856944699860399242164 : Rat) / 127736463202979976192793275)
def q11EdgeS004G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P05LogP1 : Rat := ((1324065423688486424521 : Rat) / 1290267305080605820129225)
def q11EdgeS004G008082P05LogP2 : Rat := ((1753149246207371067300324431515710630079441 : Rat) / 1664789718559969133617397083215954974195699100625)
def q11EdgeS004G008082P05LogP3 : Rat := ((2321284299468713374115964762292787954519285111610409408280372761 : Rat) / 2148023743692271595522931818246742827006767647011047513644579853778265625)
def q11EdgeS004G008082P05LogP4 : Rat := ((3073532279477473376602560824887569141265271263913838714211570660223076036321970872481 : Rat) / 2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625)
def q11EdgeS004G008082P05LogP5 : Rat := ((4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601 : Rat) / 3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625)
def q11EdgeS004G008082P05LogP6 : Rat := ((5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121 : Rat) / 4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625)
theorem q11EdgeS004G008082P05LogH6_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 6 0 = q11EdgeS004G008082P05LogH6 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P05LogH5_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 5 1 = q11EdgeS004G008082P05LogH5 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1290267305080605820129225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH6)) = q11EdgeS004G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 5 0 q11EdgeS004G008082P05LogH6 q11EdgeS004G008082P05LogH5 q11EdgeS004G008082P05LogH6_exact hBridge32
theorem q11EdgeS004G008082P05LogH4_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 4 2 = q11EdgeS004G008082P05LogH4 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH4 = N3.frac (14204856944699860399242164) (127736463202979976192793275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14192940355886664021421475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (1 : Int) * (14192940355886664021421475 : Int) = (1324065423688486424521 : Int) * 1290267305080605820129225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH5) = N3.frac (1324065423688486424521) (14192940355886664021421475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14192940355886664021421475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127736463202979976192793275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14192940355886664021421475 + (1324065423688486424521 : Int) * 9) * (127736463202979976192793275 : Int) = (14204856944699860399242164 : Int) * 9 * 14192940355886664021421475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH5)) = N3.frac (14204856944699860399242164) (127736463202979976192793275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127736463202979976192793275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127736463202979976192793275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14204856944699860399242164 : Int) * 127736463202979976192793275 = (14204856944699860399242164 : Int) * 127736463202979976192793275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH5)) = q11EdgeS004G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 4 1 q11EdgeS004G008082P05LogH5 q11EdgeS004G008082P05LogH4 q11EdgeS004G008082P05LogH5_exact hBridge32
theorem q11EdgeS004G008082P05LogH3_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 3 3 = q11EdgeS004G008082P05LogH3 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH3 = N3.frac (164945839256939372744176076833426544588866917885983) (1153699274962058609596856178668656797117619476733125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH4 = N3.frac (14204856944699860399242164) (127736463202979976192793275) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (127736463202979976192793275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (164814182137436944228122311238379542445374210961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (14204856944699860399242164 : Int) * (164814182137436944228122311238379542445374210961875 : Int) = (18808159928918359436252227863857449070386703444 : Int) * 1290267305080605820129225 * 127736463202979976192793275 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH4) = N3.frac (18808159928918359436252227863857449070386703444) (164814182137436944228122311238379542445374210961875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164814182137436944228122311238379542445374210961875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1153699274962058609596856178668656797117619476733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 164814182137436944228122311238379542445374210961875 + (18808159928918359436252227863857449070386703444 : Int) * 7) * (1153699274962058609596856178668656797117619476733125 : Int) = (164945839256939372744176076833426544588866917885983 : Int) * 7 * 164814182137436944228122311238379542445374210961875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH4)) = N3.frac (164945839256939372744176076833426544588866917885983) (1153699274962058609596856178668656797117619476733125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1153699274962058609596856178668656797117619476733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1153699274962058609596856178668656797117619476733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164945839256939372744176076833426544588866917885983 : Int) * 1153699274962058609596856178668656797117619476733125 = (164945839256939372744176076833426544588866917885983 : Int) * 1153699274962058609596856178668656797117619476733125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH4)) = q11EdgeS004G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 3 2 q11EdgeS004G008082P05LogH4 q11EdgeS004G008082P05LogH3 q11EdgeS004G008082P05LogH4_exact hBridge32
theorem q11EdgeS004G008082P05LogH2_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 2 4 = q11EdgeS004G008082P05LogH2 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH2 = N3.frac (297934489958290235546845847965135793508603593133833476502042598473281004768) (1488580454378744215697391750044992779115689979378655926955693838668338078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH3 = N3.frac (164945839256939372744176076833426544588866917885983) (1153699274962058609596856178668656797117619476733125) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1153699274962058609596856178668656797117619476733125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (164945839256939372744176076833426544588866917885983 : Int) * (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) = (218399082541392407367497956137237685465597258102291110903830739613389143 : Int) * 1290267305080605820129225 * 1153699274962058609596856178668656797117619476733125 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH3) = N3.frac (218399082541392407367497956137237685465597258102291110903830739613389143) (1488580454378744215697391750044992779115689979378655926955693838668338078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1488580454378744215697391750044992779115689979378655926955693838668338078125 + (218399082541392407367497956137237685465597258102291110903830739613389143 : Int) * 5) * (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) = (297934489958290235546845847965135793508603593133833476502042598473281004768 : Int) * 5 * 1488580454378744215697391750044992779115689979378655926955693838668338078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH3)) = N3.frac (297934489958290235546845847965135793508603593133833476502042598473281004768) (1488580454378744215697391750044992779115689979378655926955693838668338078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297934489958290235546845847965135793508603593133833476502042598473281004768 : Int) * 1488580454378744215697391750044992779115689979378655926955693838668338078125 = (297934489958290235546845847965135793508603593133833476502042598473281004768 : Int) * 1488580454378744215697391750044992779115689979378655926955693838668338078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH3)) = q11EdgeS004G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 2 3 q11EdgeS004G008082P05LogH3 q11EdgeS004G008082P05LogH2 q11EdgeS004G008082P05LogH3_exact hBridge32
theorem q11EdgeS004G008082P05LogH1_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 1 5 = q11EdgeS004G008082P05LogH1 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH1 = N3.frac (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503) (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH2 = N3.frac (297934489958290235546845847965135793508603593133833476502042598473281004768) (1488580454378744215697391750044992779115689979378655926955693838668338078125) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1488580454378744215697391750044992779115689979378655926955693838668338078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (297934489958290235546845847965135793508603593133833476502042598473281004768 : Int) * (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) = (394484756678036664818975106695786008749080576619045767164484029182650546352108229188426673116128 : Int) * 1290267305080605820129225 * 1488580454378744215697391750044992779115689979378655926955693838668338078125 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH2) = N3.frac (394484756678036664818975106695786008749080576619045767164484029182650546352108229188426673116128) (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 + (394484756678036664818975106695786008749080576619045767164484029182650546352108229188426673116128 : Int) * 3) * (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) = (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503 : Int) * 3 * 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH2)) = N3.frac (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503) (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503 : Int) * 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 = (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503 : Int) * 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH2)) = q11EdgeS004G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 1 4 q11EdgeS004G008082P05LogH2 q11EdgeS004G008082P05LogH1 q11EdgeS004G008082P05LogH2_exact hBridge32
theorem q11EdgeS004G008082P05LogH0_exact : hsum (q11EdgeS004G008082P05LogY ^ 2) 0 6 = q11EdgeS004G008082P05LogH0 := by
  have hBridge1 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt2 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge6 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge8 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P05LogH0 = N3.frac (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188) (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P05LogH1 = N3.frac (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503) (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125) := rfl
  have hInt19 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1324065423688486424521 : Int) * (640616715178986702273400783824504058342471987797508117410572694928859976741979387646323651888350503 : Int) * (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) = (848218442405391460378973853683141971633013502463020944420469505492710003707161213602955107697351966325923676702901884063 : Int) * 1290267305080605820129225 * 1920666691266925996825745426153424817001168721662667214930224632699031978586881838251405675645703125 := rfl
  have hBridge23 : ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH1) = N3.frac (848218442405391460378973853683141971633013502463020944420469505492710003707161213602955107697351966325923676702901884063) (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 + (848218442405391460378973853683141971633013502463020944420469505492710003707161213602955107697351966325923676702901884063 : Int) * 1) * (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) = (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188 : Int) * 1 * 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH1)) = N3.frac (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188) (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188 : Int) * 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 = (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188 : Int) * 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P05LogY ^ 2) * q11EdgeS004G008082P05LogH1)) = q11EdgeS004G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 0 5 q11EdgeS004G008082P05LogH1 q11EdgeS004G008082P05LogH0 q11EdgeS004G008082P05LogH1_exact hBridge32
theorem q11EdgeS004G008082P05LogP0_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P05LogP0 := by
  have hBridge1 : q11EdgeS004G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P05LogP1_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P05LogP1 := by
  have hBridge1 : q11EdgeS004G008082P05LogP1 = N3.frac (1324065423688486424521) (1290267305080605820129225) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1324065423688486424521 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP0 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1324065423688486424521 : Int) * 1290267305080605820129225 = (1324065423688486424521 : Int) * 1290267305080605820129225 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP0 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 0 q11EdgeS004G008082P05LogP0 q11EdgeS004G008082P05LogP1 q11EdgeS004G008082P05LogP0_exact hBridge19
theorem q11EdgeS004G008082P05LogP2_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P05LogP2 := by
  have hBridge1 : q11EdgeS004G008082P05LogP2 = N3.frac (1753149246207371067300324431515710630079441) (1664789718559969133617397083215954974195699100625) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP1 = N3.frac (1324065423688486424521) (1290267305080605820129225) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1664789718559969133617397083215954974195699100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1324065423688486424521 : Int) * (1324065423688486424521 : Int) * (1664789718559969133617397083215954974195699100625 : Int) = (1753149246207371067300324431515710630079441 : Int) * 1290267305080605820129225 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP1 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (1753149246207371067300324431515710630079441) (1664789718559969133617397083215954974195699100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1664789718559969133617397083215954974195699100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1664789718559969133617397083215954974195699100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1753149246207371067300324431515710630079441 : Int) * 1664789718559969133617397083215954974195699100625 = (1753149246207371067300324431515710630079441 : Int) * 1664789718559969133617397083215954974195699100625 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP1 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 1 q11EdgeS004G008082P05LogP1 q11EdgeS004G008082P05LogP2 q11EdgeS004G008082P05LogP1_exact hBridge19
theorem q11EdgeS004G008082P05LogP3_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P05LogP3 := by
  have hBridge1 : q11EdgeS004G008082P05LogP3 = N3.frac (2321284299468713374115964762292787954519285111610409408280372761) (2148023743692271595522931818246742827006767647011047513644579853778265625) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP2 = N3.frac (1753149246207371067300324431515710630079441) (1664789718559969133617397083215954974195699100625) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (1664789718559969133617397083215954974195699100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2148023743692271595522931818246742827006767647011047513644579853778265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1753149246207371067300324431515710630079441 : Int) * (1324065423688486424521 : Int) * (2148023743692271595522931818246742827006767647011047513644579853778265625 : Int) = (2321284299468713374115964762292787954519285111610409408280372761 : Int) * 1664789718559969133617397083215954974195699100625 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP2 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (2321284299468713374115964762292787954519285111610409408280372761) (2148023743692271595522931818246742827006767647011047513644579853778265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2148023743692271595522931818246742827006767647011047513644579853778265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148023743692271595522931818246742827006767647011047513644579853778265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2321284299468713374115964762292787954519285111610409408280372761 : Int) * 2148023743692271595522931818246742827006767647011047513644579853778265625 = (2321284299468713374115964762292787954519285111610409408280372761 : Int) * 2148023743692271595522931818246742827006767647011047513644579853778265625 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP2 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 2 q11EdgeS004G008082P05LogP2 q11EdgeS004G008082P05LogP3 q11EdgeS004G008082P05LogP2_exact hBridge19
theorem q11EdgeS004G008082P05LogP4_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P05LogP4 := by
  have hBridge1 : q11EdgeS004G008082P05LogP4 = N3.frac (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481) (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP3 = N3.frac (2321284299468713374115964762292787954519285111610409408280372761) (2148023743692271595522931818246742827006767647011047513644579853778265625) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (2148023743692271595522931818246742827006767647011047513644579853778265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2321284299468713374115964762292787954519285111610409408280372761 : Int) * (1324065423688486424521 : Int) * (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 : Int) = (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481 : Int) * 2148023743692271595522931818246742827006767647011047513644579853778265625 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP3 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481) (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481 : Int) * 2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 = (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481 : Int) * 2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP3 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 3 q11EdgeS004G008082P05LogP3 q11EdgeS004G008082P05LogP4 q11EdgeS004G008082P05LogP3_exact hBridge19
theorem q11EdgeS004G008082P05LogP5_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P05LogP5 := by
  have hBridge1 : q11EdgeS004G008082P05LogP5 = N3.frac (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601) (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP4 = N3.frac (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481) (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3073532279477473376602560824887569141265271263913838714211570660223076036321970872481 : Int) * (1324065423688486424521 : Int) * (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 : Int) = (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601 : Int) * 2771524807022981236400787050726442737375423840783069574213888358873062018162888655485433875390625 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP4 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601) (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601 : Int) * 3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 = (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601 : Int) * 3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP4 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 4 q11EdgeS004G008082P05LogP4 q11EdgeS004G008082P05LogP5 q11EdgeS004G008082P05LogP4_exact hBridge19
theorem q11EdgeS004G008082P05LogP6_exact : (q11EdgeS004G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P05LogP6 := by
  have hBridge1 : q11EdgeS004G008082P05LogP6 = N3.frac (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121) (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625) := rfl
  have hBridge2 : q11EdgeS004G008082P05LogP5 = N3.frac (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601) (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625) := rfl
  have hBridge3 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hInt4 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge8 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge10 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge9.trans hBridge8
  have hInt11 : (3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4069557819846580255109832552708054163250415021152722463167524806682048679778346703968864778013350522506601 : Int) * (1324065423688486424521 : Int) * (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 : Int) = (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121 : Int) * 3576007843721588103034990862411949602133289111439235518419659137345772059556098559588510206097167723102369340984853515625 * 1290267305080605820129225 := rfl
  have hBridge15 : (q11EdgeS004G008082P05LogP5 * (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121) (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121 : Int) * 4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 = (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121 : Int) * 4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 := rfl
  have hBridge19 : (q11EdgeS004G008082P05LogP5 * (q11EdgeS004G008082P05LogY ^ 2)) = q11EdgeS004G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05LogY ^ 2) 5 q11EdgeS004G008082P05LogP5 q11EdgeS004G008082P05LogP6 q11EdgeS004G008082P05LogP5_exact hBridge19
def q11EdgeS004G008082P05LogPositive : QI := ⟨((416295803995 : Rat) / 549755813888), ((104073950999 : Rat) / 137438953472)⟩
theorem q11EdgeS004G008082P05LogPositive_exact : logPos q11EdgeS004G008082P05LogArgument q11EdgeS004G008082P05LogK = q11EdgeS004G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P05LogArgument q11EdgeS004G008082P05LogK q11EdgeS004G008082P05LogDown q11EdgeS004G008082P05LogUp q11EdgeS004G008082P05LogY q11EdgeS004G008082P05LogH0 q11EdgeS004G008082P05LogP6 q11EdgeS004G008082P05LogPositive
    q11EdgeS004G008082P05LogDown_exact q11EdgeS004G008082P05LogUp_exact q11EdgeS004G008082P05LogY_exact q11EdgeS004G008082P05LogH0_exact q11EdgeS004G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05LogDown = N3.frac (586143523677) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G008082P05LogUp = N3.frac (1172287047355) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P05LogY = N3.frac (36387709789) (1135899337565) := rfl
  have hBridge7 : q11EdgeS004G008082P05LogH0 = N3.frac (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188) (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125) := rfl
  have hBridge8 : q11EdgeS004G008082P05LogP6 = N3.frac (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121) (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (586143523677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586143523676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1135899337565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135899337564 rfl
  have hInt15 : (0 : Int) * 1135899337565 ≤ (36387709789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36387709789 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G008082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36387709789 : Int) * (2479021654141465946863627641505164216250002367729853235209244251686112747276083463008440527933034584076267876979206388212188 : Int) * (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) = (90205920511546392825499777378848446645692724027516758274356736520370744569415625312493250787893210471467556149742516041799967496708332 : Int) * 1135899337565 * 2478173435699060555403248667651481074278369354227390214264823782180620037272376301794837572825337232109941953302503486328125 := rfl
  have hBridge21 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0) = N3.frac (90205920511546392825499777378848446645692724027516758274356736520370744569415625312493250787893210471467556149742516041799967496708332) (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (90205920511546392825499777378848446645692724027516758274356736520370744569415625312493250787893210471467556149742516041799967496708332 : Int) * (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) = (180411841023092785650999554757696893291385448055033516548713473040741489138831250624986501575786420942935112299485032083599934993416664 : Int) * 1 * 2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) = N3.frac (180411841023092785650999554757696893291385448055033516548713473040741489138831250624986501575786420942935112299485032083599934993416664) (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5241046362857691805842629440127038551777476255623589107467055739224125536189154664811179851974088342148808288190802982874573949811311769743970422061767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36387709789 : Int) * (5388360798959955393353096242970204185536054306723620089278299125573709282091403599647053118142277010351717748201279861110763121 : Int) * (5241046362857691805842629440127038551777476255623589107467055739224125536189154664811179851974088342148808288190802982874573949811311769743970422061767578125 : Int) = (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 1135899337565 * 4614006003465761697054740055096194162712260262276358789071916698722831107181775817211764527378574730323936764088258915116091543920603633056640625 := rfl
  have hBridge31 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) = N3.frac (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469) (5241046362857691805842629440127038551777476255623589107467055739224125536189154664811179851974088342148808288190802982874573949811311769743970422061767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1135899337565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (36387709789 : Int) * (36387709789 : Int) * (1290267305080605820129225 : Int) = (1324065423688486424521 : Int) * 1135899337565 * 1135899337565 := rfl
  have hBridge36 : (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) = N3.frac (1324065423688486424521) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G008082P05LogY ^ 2) = (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogY) := pow_two q11EdgeS004G008082P05LogY
  have hBridge38 : (q11EdgeS004G008082P05LogY ^ 2) = N3.frac (1324065423688486424521) (1290267305080605820129225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1290267305080605820129225 - (1324065423688486424521 : Int) * 1) * (1290267305080605820129225 : Int) = (1288943239656917333704704 : Int) * 1 * 1290267305080605820129225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2)) = N3.frac (1288943239656917333704704) (1290267305080605820129225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5241046362857691805842629440127038551777476255623589107467055739224125536189154664811179851974088342148808288190802982874573949811311769743970422061767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1290267305080605820129225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5235668029046021172637674373330082208412333797604923933679643367549942319309954466145394654856260653980324847327207904747810752521470292386224537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1288943239656917333704704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 1290267305080605820129225 * (5235668029046021172637674373330082208412333797604923933679643367549942319309954466145394654856260653980324847327207904747810752521470292386224537600000000000 : Int) = (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 5241046362857691805842629440127038551777476255623589107467055739224125536189154664811179851974088342148808288190802982874573949811311769743970422061767578125 * (1288943239656917333704704 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))) = N3.frac (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469) (5235668029046021172637674373330082208412333797604923933679643367549942319309954466145394654856260653980324847327207904747810752521470292386224537600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5235668029046021172637674373330082208412333797604923933679643367549942319309954466145394654856260653980324847327207904747810752521470292386224537600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * (2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 : Int) = (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 1 * 5235668029046021172637674373330082208412333797604923933679643367549942319309954466145394654856260653980324847327207904747810752521470292386224537600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2)))) = N3.frac (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469) (2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1172287047355 : Int) * 549755813888 - (586143523677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1172287047354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (586143523677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1172287047354 : Int) = (1 : Int) * 1099511627776 * (586143523677 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) / q11EdgeS004G008082P05LogDown) = N3.frac (1) (1172287047354) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((180411841023092785650999554757696893291385448055033516548713473040741489138831250624986501575786420942935112299485032083599934993416664 : Int) * 2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 - (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625) * (604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000 : Int) = (38756770473462325706070994802196605518774424353544046247462389998547359847079635193844622712312971898216953139814410166183886823793752625265161272882494535237 : Int) * 2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 * 2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) = N3.frac (38756770473462325706070994802196605518774424353544046247462389998547359847079635193844622712312971898216953139814410166183886823793752625265161272882494535237) (604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((38756770473462325706070994802196605518774424353544046247462389998547359847079635193844622712312971898216953139814410166183886823793752625265161272882494535237 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000) * (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Int) = (4471840781231727019346616898421195958767013635283926317851072547460798281983847224831255078302105074216503322840392226137061105889572569927931171754913349466156798749 : Int) * 604719657354815445439651390119624495071624553623368714339998808952018337880299740839793082635898105534727519866292512998372141916229818770608934092800000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogK : Rat) * L2.lo)) = N3.frac (4471840781231727019346616898421195958767013635283926317851072547460798281983847224831255078302105074216503322840392226137061105889572569927931171754913349466156798749) (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((180411841023092785650999554757696893291385448055033516548713473040741489138831250624986501575786420942935112299485032083599934993416664 : Int) * 2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 + (196070108990979029885717805693786021277359055509202679240149019036908601484997529155626911692028706664324854239188748344468675631271891469 : Int) * 2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625) * (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) = (7751354094692465159331077031205783465195210116814637615520454728759799531205696397779279319676366073623317268306334529020393896459790872081937882906021678783 : Int) * 2814955563981743007575371143034286196563934309875289376762176747660424151518657850682160519509073007401413712006915874176220221728515625 * 2617834014523010586318837186665041104206166898802461966839821683774971159654977233072697327428130326990162423663603952373905376260735146193112268800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) = N3.frac (7751354094692465159331077031205783465195210116814637615520454728759799531205696397779279319676366073623317268306334529020393896459790872081937882906021678783) (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1172287047354 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7751354094692465159331077031205783465195210116814637615520454728759799531205696397779279319676366073623317268306334529020393896459790872081937882906021678783 : Int) * 1172287047354 + (1 : Int) * 120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000) * (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) = (7751354094795634371806766176879280206011375641473379592557311882566560248014000749730308091537644202450315357198626265231471581412623868717396811546021678783 : Int) * 120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 * 1172287047354 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) / q11EdgeS004G008082P05LogDown)) = N3.frac (7751354094795634371806766176879280206011375641473379592557311882566560248014000749730308091537644202450315357198626265231471581412623868717396811546021678783) (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7751354094795634371806766176879280206011375641473379592557311882566560248014000749730308091537644202450315357198626265231471581412623868717396811546021678783 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000) * (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Int) = (4471840781236764579440050059940283956391252944306802062093218972928657755688245343617963438490147543502386298707722492401789607873319242108792450336591510378740870371 : Int) * 120943931470963089087930278023924899014324910724673742867999761790403667576059948167958616527179621106945503973258502599674428383245963754121786818560000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) / q11EdgeS004G008082P05LogDown)) + ((q11EdgeS004G008082P05LogK : Rat) * L2.hi)) = N3.frac (4471840781236764579440050059940283956391252944306802062093218972928657755688245343617963438490147543502386298707722492401789607873319242108792450336591510378740870371) (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (832591607990 : Int) * 5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 ≤ (4471840781231727019346616898421195958767013635283926317851072547460798281983847224831255078302105074216503322840392226137061105889572569927931171754913349466156798749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730629747797130129873269269399588084493784049751985974392511411058478344133091788633503820490288448711547212679807118455208266655816736754914117366402415362230452224 rfl
  have hInt114 : (4471840781231727019346616898421195958767013635283926317851072547460798281983847224831255078302105074216503322840392226137061105889572569927931171754913349466156798749 : Int) * 1099511627776 < ((832591607990 : Int)+1) * 5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4174835656058489454498326337237369875190049481726224126584039457613575736729210368005100502125903988151026223514455703794519681744865087176813754633597584637769547775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogK : Rat) * L2.lo))) = N3.frac (832591607990) 1099511627776 := root129_rdn_cert (832591607990 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((832591607992 : Int)-1) * 5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 < (4471840781236764579440050059940283956391252944306802062093218972928657755688245343617963438490147543502386298707722492401789607873319242108792450336591510378740870371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1364020242291624615612042825574413582317544090543651643721992845531868500796704895337188353413771105184200256608678847056828943056975199812745520111772646917219024895 rfl
  have hInt118 : (4471840781236764579440050059940283956391252944306802062093218972928657755688245343617963438490147543502386298707722492401789607873319242108792450336591510378740870371 : Int) * 1099511627776 ≤ (832591607992 : Int) * 5905465403855619584371595606636957959683833531478210100976550868672054080862302156638604322616192436862573436194262822249727948400681823931727872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4541445161563994968759552781062544377366289440934558457254558023140185580065597261301415969202421331678373179585583975192899005343706624118982351888227353082780975104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) / q11EdgeS004G008082P05LogDown)) + ((q11EdgeS004G008082P05LogK : Rat) * L2.hi))) = N3.frac (832591607992) 1099511627776 := root129_rup_cert (832591607992 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G008082P05LogPositive.lo = N3.frac (416295803995) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G008082P05LogPositive.hi = N3.frac (104073950999) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (832591607990 : Int) * 549755813888 = (416295803995 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogK : Rat) * L2.lo))) = q11EdgeS004G008082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (832591607992 : Int) * 137438953472 = (104073950999 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G008082P05LogY * q11EdgeS004G008082P05LogP6) / ((1 : Rat) - (q11EdgeS004G008082P05LogY ^ 2))))) + ((q11EdgeS004G008082P05LogUp - q11EdgeS004G008082P05LogDown) / q11EdgeS004G008082P05LogDown)) + ((q11EdgeS004G008082P05LogK : Rat) * L2.hi))) = q11EdgeS004G008082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G008082P05LogValue : QI := ⟨((416295803995 : Rat) / 549755813888), ((104073950999 : Rat) / 137438953472)⟩
theorem q11EdgeS004G008082P05LogValue_exact : logI q11EdgeS004G008082P05LogArgument = q11EdgeS004G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P05LogArgument q11EdgeS004G008082P05LogK q11EdgeS004G008082P05LogPositive q11EdgeS004G008082P05LogValue q11EdgeS004G008082P05LogK_exact q11EdgeS004G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05LogArgument = N3.frac (3894667712012435058025504163642889425129) (1826443636542094389660469039779006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1826443636542094389660469039779006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1826443636542094389660469039779006249999 rfl
  have hInt7 : (0 : Int) * 1826443636542094389660469039779006250000 < (3894667712012435058025504163642889425129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3894667712012435058025504163642889425128 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P05LogPositive.lo = N3.frac (416295803995) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G008082P05LogPositive.hi = N3.frac (104073950999) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G008082P05LogValue.lo = N3.frac (416295803995) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G008082P05LogValue.hi = N3.frac (104073950999) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (416295803995 : Int) * 549755813888 = (416295803995 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G008082P05LogPositive.lo = q11EdgeS004G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104073950999 : Int) * 137438953472 = (104073950999 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G008082P05LogPositive.hi = q11EdgeS004G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P05AtanMagnitude : Rat := ((56053305446582664877 : Rat) / 27435281309375000000)
def q11EdgeS004G008082P05AtanReduced : Rat := ((27435281309375000000 : Rat) / 56053305446582664877)
def q11EdgeS004G008082P05AtanRatio : Rat := ((-1182742827832664877 : Rat) / 139541892202540329754)
def q11EdgeS004G008082P05AtanDown : Rat := ((-582459267 : Rat) / 68719476736)
def q11EdgeS004G008082P05AtanUp : Rat := ((-9319348271 : Rat) / 1099511627776)
def q11EdgeS004G008082P05AtanIndex : Nat := 2
theorem q11EdgeS004G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P05AtanArgument = q11EdgeS004G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P05AtanArgument = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt5 : (0 : Int) * 27435281309375000000 ≤ (56053305446582664877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56053305446582664877 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P05AtanMagnitude = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hInt8 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56053305446582664877 : Int) * 27435281309375000000 = (56053305446582664877 : Int) * 27435281309375000000 := rfl
  have hBridge11 : q11EdgeS004G008082P05AtanArgument = q11EdgeS004G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P05AtanMagnitude = q11EdgeS004G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P05AtanMagnitude = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt5 : (1 : Int) * 27435281309375000000 < (56053305446582664877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28618024137207664876 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27435281309375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27435281309375000000 * (56053305446582664877 : Int) = (27435281309375000000 : Int) * 1 * (56053305446582664877 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P05AtanMagnitude) = N3.frac (27435281309375000000) (56053305446582664877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P05AtanReduced = N3.frac (27435281309375000000) (56053305446582664877) := rfl
  have hInt14 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27435281309375000000 : Int) * 56053305446582664877 = (27435281309375000000 : Int) * 56053305446582664877 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P05AtanMagnitude) = q11EdgeS004G008082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P05AtanIndex_exact : atIdx q11EdgeS004G008082P05AtanReduced = q11EdgeS004G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P05AtanReduced = N3.frac (27435281309375000000) (56053305446582664877) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (56053305446582664877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56053305446582664876 rfl
  have hInt12 : (1 : Int) * 56053305446582664877 ≤ (27435281309375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163428945028417335123 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (56053305446582664877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56053305446582664876 rfl
  have hInt24 : (3 : Int) * 56053305446582664877 ≤ (27435281309375000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51322334135252005369 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (56053305446582664877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56053305446582664876 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (27435281309375000000 : Int) * 8 < (5 : Int) * 56053305446582664877 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60784276757913324384 rfl
  have hBridge37 : q11EdgeS004G008082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P05AtanIndex]
theorem q11EdgeS004G008082P05AtanRatio_exact : (q11EdgeS004G008082P05AtanReduced - (q11EdgeS004G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P05AtanReduced * ((q11EdgeS004G008082P05AtanIndex : Rat) / 4)) = q11EdgeS004G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P05AtanReduced = N3.frac (27435281309375000000) (56053305446582664877) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112106610893165329754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27435281309375000000 : Int) * 2 - (1 : Int) * 56053305446582664877) * (112106610893165329754 : Int) = (-1182742827832664877 : Int) * 56053305446582664877 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P05AtanReduced - ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1182742827832664877) (112106610893165329754) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27435281309375000000 : Int) * (1 : Int) * (56053305446582664877 : Int) = (13717640654687500000 : Int) * 56053305446582664877 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P05AtanReduced * ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (13717640654687500000) (56053305446582664877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 56053305446582664877 + (13717640654687500000 : Int) * 1) * (56053305446582664877 : Int) = (69770946101270164877 : Int) * 1 * 56053305446582664877 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P05AtanReduced * ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (69770946101270164877) (56053305446582664877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (112106610893165329754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (56053305446582664877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139541892202540329754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69770946101270164877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1182742827832664877 : Int) * 56053305446582664877 * (139541892202540329754 : Int) = (-1182742827832664877 : Int) * 112106610893165329754 * (69770946101270164877 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P05AtanReduced - ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P05AtanReduced * ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1182742827832664877) (139541892202540329754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P05AtanRatio = N3.frac (-1182742827832664877) (139541892202540329754) := rfl
  have hInt35 : (139541892202540329754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139541892202540329754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1182742827832664877 : Int) * 139541892202540329754 = (-1182742827832664877 : Int) * 139541892202540329754 := rfl
  have hBridge38 : ((q11EdgeS004G008082P05AtanReduced - ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P05AtanReduced * ((q11EdgeS004G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P05AtanDown_exact : rdn q11EdgeS004G008082P05AtanRatio = q11EdgeS004G008082P05AtanDown := by
  have hBridge1 : q11EdgeS004G008082P05AtanRatio = N3.frac (-1182742827832664877) (139541892202540329754) := rfl
  have hInt2 : 0 < (139541892202540329754 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-9319348272 : Int) * 139541892202540329754 ≤ (-1182742827832664877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98671819049077261536 rfl
  have hInt4 : (-1182742827832664877 : Int) * 1099511627776 < ((-9319348272 : Int)+1) * 139541892202540329754 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40870073153463068217 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P05AtanRatio) = N3.frac (-9319348272) 1099511627776 := root129_rdn_cert (-9319348272 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-9319348272 : Int) * 68719476736 = (-582459267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P05AtanRatio) = q11EdgeS004G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P05AtanUp_exact : rup q11EdgeS004G008082P05AtanRatio = q11EdgeS004G008082P05AtanUp := by
  have hBridge1 : q11EdgeS004G008082P05AtanRatio = N3.frac (-1182742827832664877) (139541892202540329754) := rfl
  have hInt2 : 0 < (139541892202540329754 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-9319348271 : Int)-1) * 139541892202540329754 < (-1182742827832664877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98671819049077261535 rfl
  have hInt4 : (-1182742827832664877 : Int) * 1099511627776 ≤ (-9319348271 : Int) * 139541892202540329754 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40870073153463068218 rfl
  have hBridge5 : (rup q11EdgeS004G008082P05AtanRatio) = N3.frac (-9319348271) 1099511627776 := root129_rup_cert (-9319348271 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P05AtanUp = N3.frac (-9319348271) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-9319348271 : Int) * 1099511627776 = (-9319348271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P05AtanRatio) = q11EdgeS004G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P05AtanH0 : Rat := ((904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797 : Rat) / (385 * 2 ^ 360))
def q11EdgeS004G008082P05AtanH1 : Rat := ((191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS004G008082P05AtanH2 : Rat := ((8108630366908226788060935677349320952074420467215758453117587048277 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G008082P05AtanH3 : Rat := ((245294491096523522402695580230390902197159991 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G008082P05AtanH4 : Rat := ((51942977982386669755055 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P05AtanP1 : Rat := ((339258797714177289 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G008082P05AtanP2 : Rat := ((115096531826469065331771866123389521 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G008082P05AtanP3 : Rat := ((39047511008519436935301224700474899371339504598788569 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G008082P05AtanP4 : Rat := ((13247211638481406480049727698769696744381697254332029269257345892609441 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G008082P05AtanP5 : Rat := ((4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G008082P05AtanP6 : Rat := ((1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G008082P05AtanH6_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 6 0 = q11EdgeS004G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P05AtanH5_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 5 1 = q11EdgeS004G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-339258797714177289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH6)) = q11EdgeS004G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 5 0 q11EdgeS004G008082P05AtanH6 q11EdgeS004G008082P05AtanH5 q11EdgeS004G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2a17b2944842342f : q11EdgeS004G008082P05AtanH4 = N3.frac (51942977982386669755055) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanH4_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 4 2 = q11EdgeS004G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH4 = N3.frac (51942977982386669755055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2a17b2944842342f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-339258797714177289 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-339258797714177289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH5) = N3.frac (-339258797714177289) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-339258797714177289 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51942977982386669755055 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH5)) = N3.frac (51942977982386669755055) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51942977982386669755055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51942977982386669755055 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH5)) = q11EdgeS004G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 4 1 q11EdgeS004G008082P05AtanH5 q11EdgeS004G008082P05AtanH4 q11EdgeS004G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f682b0b363eb29b9 : q11EdgeS004G008082P05AtanH3 = N3.frac (245294491096523522402695580230390902197159991) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanH3_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 3 3 = q11EdgeS004G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH3 = N3.frac (245294491096523522402695580230390902197159991) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f682b0b363eb29b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH4 = N3.frac (51942977982386669755055) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2a17b2944842342f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-339258797714177289 : Int) * (51942977982386669755055 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-1958012473333164885331538391582052660655 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH4) = N3.frac (-1958012473333164885331538391582052660655) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-1958012473333164885331538391582052660655 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245294491096523522402695580230390902197159991 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH4)) = N3.frac (245294491096523522402695580230390902197159991) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245294491096523522402695580230390902197159991 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245294491096523522402695580230390902197159991 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH4)) = q11EdgeS004G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 3 2 q11EdgeS004G008082P05AtanH4 q11EdgeS004G008082P05AtanH3 q11EdgeS004G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_21a4957bb3c77e37 : q11EdgeS004G008082P05AtanH2 = N3.frac (8108630366908226788060935677349320952074420467215758453117587048277) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanH2_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 2 4 = q11EdgeS004G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH2 = N3.frac (8108630366908226788060935677349320952074420467215758453117587048277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_21a4957bb3c77e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH3 = N3.frac (245294491096523522402695580230390902197159991) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f682b0b363eb29b9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-339258797714177289 : Int) * (245294491096523522402695580230390902197159991 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-83218314135317535750490858660467296100375725304622692871644399 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH3) = N3.frac (-83218314135317535750490858660467296100375725304622692871644399) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-83218314135317535750490858660467296100375725304622692871644399 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108630366908226788060935677349320952074420467215758453117587048277 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH3)) = N3.frac (8108630366908226788060935677349320952074420467215758453117587048277) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108630366908226788060935677349320952074420467215758453117587048277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108630366908226788060935677349320952074420467215758453117587048277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH3)) = q11EdgeS004G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 2 3 q11EdgeS004G008082P05AtanH3 q11EdgeS004G008082P05AtanH2 q11EdgeS004G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_da26d16e618181e8 : q11EdgeS004G008082P05AtanH1 = N3.frac (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanH1_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 1 5 = q11EdgeS004G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH1 = N3.frac (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_da26d16e618181e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH2 = N3.frac (8108630366908226788060935677349320952074420467215758453117587048277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_21a4957bb3c77e37
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-339258797714177289 : Int) * (8108630366908226788060935677349320952074420467215758453117587048277 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-2750924189385953282462319719886447383820379285723204687769517231667587859128979981053 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH2) = N3.frac (-2750924189385953282462319719886447383820379285723204687769517231667587859128979981053) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-2750924189385953282462319719886447383820379285723204687769517231667587859128979981053 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH2)) = N3.frac (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH2)) = q11EdgeS004G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 1 4 q11EdgeS004G008082P05AtanH2 q11EdgeS004G008082P05AtanH1 q11EdgeS004G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9cfd62e9992b8850 : q11EdgeS004G008082P05AtanH0 = N3.frac (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanH0_exact : hsum (-q11EdgeS004G008082P05AtanDown ^ 2) 0 6 = q11EdgeS004G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge8 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (-339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P05AtanH0 = N3.frac (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9cfd62e9992b8850
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P05AtanH1 = N3.frac (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_da26d16e618181e8
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-339258797714177289 : Int) * (191461193245199699369974778577366364096524156919121701600515322552171403586247962640283401 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-21651631409762737324527044953387426491469854676021003831030910673079878060580767875198312667513159505959963 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH1) = N3.frac (-21651631409762737324527044953387426491469854676021003831030910673079878060580767875198312667513159505959963) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-21651631409762737324527044953387426491469854676021003831030910673079878060580767875198312667513159505959963 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH1)) = N3.frac (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P05AtanDown ^ 2)) * q11EdgeS004G008082P05AtanH1)) = q11EdgeS004G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P05AtanDown ^ 2) 0 5 q11EdgeS004G008082P05AtanH1 q11EdgeS004G008082P05AtanH0 q11EdgeS004G008082P05AtanH1_exact hBridge33
theorem q11EdgeS004G008082P05AtanP0_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9768677747cd7a1b : q11EdgeS004G008082P05AtanP1 = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP1_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP1 = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9768677747cd7a1b
  have hBridge2 : q11EdgeS004G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP0 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339258797714177289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (339258797714177289 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP0 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 0 q11EdgeS004G008082P05AtanP0 q11EdgeS004G008082P05AtanP1 q11EdgeS004G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_81c830c0381f3c42 : q11EdgeS004G008082P05AtanP2 = N3.frac (115096531826469065331771866123389521) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP2_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP2 = N3.frac (115096531826469065331771866123389521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_81c830c0381f3c42
  have hBridge2 : q11EdgeS004G008082P05AtanP1 = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9768677747cd7a1b
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339258797714177289 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (115096531826469065331771866123389521 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP1 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (115096531826469065331771866123389521) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115096531826469065331771866123389521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (115096531826469065331771866123389521 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP1 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 1 q11EdgeS004G008082P05AtanP1 q11EdgeS004G008082P05AtanP2 q11EdgeS004G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2630b1e87bd72cd6 : q11EdgeS004G008082P05AtanP3 = N3.frac (39047511008519436935301224700474899371339504598788569) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP3_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP3 = N3.frac (39047511008519436935301224700474899371339504598788569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2630b1e87bd72cd6
  have hBridge2 : q11EdgeS004G008082P05AtanP2 = N3.frac (115096531826469065331771866123389521) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_81c830c0381f3c42
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115096531826469065331771866123389521 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (39047511008519436935301224700474899371339504598788569 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP2 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (39047511008519436935301224700474899371339504598788569) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39047511008519436935301224700474899371339504598788569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (39047511008519436935301224700474899371339504598788569 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP2 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 2 q11EdgeS004G008082P05AtanP2 q11EdgeS004G008082P05AtanP3 q11EdgeS004G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd8313ba58b94d43 : q11EdgeS004G008082P05AtanP4 = N3.frac (13247211638481406480049727698769696744381697254332029269257345892609441) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP4_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP4 = N3.frac (13247211638481406480049727698769696744381697254332029269257345892609441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fd8313ba58b94d43
  have hBridge2 : q11EdgeS004G008082P05AtanP3 = N3.frac (39047511008519436935301224700474899371339504598788569) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2630b1e87bd72cd6
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39047511008519436935301224700474899371339504598788569 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (13247211638481406480049727698769696744381697254332029269257345892609441 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP3 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (13247211638481406480049727698769696744381697254332029269257345892609441) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13247211638481406480049727698769696744381697254332029269257345892609441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (13247211638481406480049727698769696744381697254332029269257345892609441 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP3 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 3 q11EdgeS004G008082P05AtanP3 q11EdgeS004G008082P05AtanP4 q11EdgeS004G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c956688ce27a3119 : q11EdgeS004G008082P05AtanP5 = N3.frac (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP5_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP5 = N3.frac (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c956688ce27a3119
  have hBridge2 : q11EdgeS004G008082P05AtanP4 = N3.frac (13247211638481406480049727698769696744381697254332029269257345892609441) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fd8313ba58b94d43
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13247211638481406480049727698769696744381697254332029269257345892609441 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP4 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP4 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 4 q11EdgeS004G008082P05AtanP4 q11EdgeS004G008082P05AtanP5 q11EdgeS004G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b73818ff7b1fc2d0 : q11EdgeS004G008082P05AtanP6 = N3.frac (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanP6_exact : (q11EdgeS004G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P05AtanP6 = N3.frac (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b73818ff7b1fc2d0
  have hBridge2 : q11EdgeS004G008082P05AtanP5 = N3.frac (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_c956688ce27a3119
  have hBridge3 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-582459267 : Int) * (-582459267 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (339258797714177289 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P05AtanDown ^ 2) = (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanDown) := pow_two q11EdgeS004G008082P05AtanDown
  have hBridge10 : (q11EdgeS004G008082P05AtanDown ^ 2) = N3.frac (339258797714177289) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4494233093536458564069574076091132810649301775577533814774628420326432477421572709185449 : Int) * (339258797714177289 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P05AtanP5 * (q11EdgeS004G008082P05AtanDown ^ 2)) = N3.frac (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P05AtanP5 * (q11EdgeS004G008082P05AtanDown ^ 2)) = q11EdgeS004G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P05AtanDown ^ 2) 5 q11EdgeS004G008082P05AtanP5 q11EdgeS004G008082P05AtanP6 q11EdgeS004G008082P05AtanP5_exact hBridge19
def q11EdgeS004G008082P05AtanSeries : QI := ⟨((-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719 : Rat) / (385 * 2 ^ 468)), ((-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929 : Rat) / (385 * 2 ^ 468))⟩
def q11EdgeS004G008082P05AtanShifted : QI := ⟨((12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409 : Rat) / (36716461181640625 * 2 ^ 468)), ((2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083 : Rat) / (7343292236328125 * 2 ^ 468))⟩
def q11EdgeS004G008082P05AtanPositive : QI := ⟨((6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Rat) / (7343292236328125 * 2 ^ 468)), ((31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Rat) / (36716461181640625 * 2 ^ 468))⟩
def q11EdgeS004G008082P05AtanValue : QI := ⟨((613321007001 : Rat) / 549755813888), ((306660503501 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c044d908eac51f76 : q11EdgeS004G008082P05AtanSeries.lo = N3.frac (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ecffab9033de2851 : q11EdgeS004G008082P05AtanSeries.hi = N3.frac (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929) (((385 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanSeries_exact : atser q11EdgeS004G008082P05AtanRatio = q11EdgeS004G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P05AtanRatio q11EdgeS004G008082P05AtanDown q11EdgeS004G008082P05AtanUp q11EdgeS004G008082P05AtanH0 q11EdgeS004G008082P05AtanP6 q11EdgeS004G008082P05AtanSeries
    q11EdgeS004G008082P05AtanDown_exact q11EdgeS004G008082P05AtanUp_exact q11EdgeS004G008082P05AtanH0_exact q11EdgeS004G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05AtanDown = N3.frac (-582459267) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G008082P05AtanUp = N3.frac (-9319348271) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G008082P05AtanH0 = N3.frac (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_9cfd62e9992b8850
  have hBridge7 : q11EdgeS004G008082P05AtanP6 = N3.frac (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_b73818ff7b1fc2d0
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-582459267 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582459266 rfl
  have hBridge11 : q11EdgeS004G008082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-582459267 : Int) * (904167242736516030000125502718941368113146311475027129218475993129227394791063669965648916065468437507789005797 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (-526640589449722200967623110221681096287160373645497990489707809815146824646322563358521782830837270122422091107179370799 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) = N3.frac (-526640589449722200967623110221681096287160373645497990489707809815146824646322563358521782830837270122422091107179370799) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082P05AtanDown) = N3.frac (582459267) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-582459267) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (582459267 : Int) * (1524708115960446614962542525305105400755555856920866774052110773143528100802856460932778785207302365067761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (888080371611272736343713751745540643081822310599684938219047060727982663387533885741120467504995778604734477391187 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) = N3.frac (888080371611272736343713751745540643081822310599684938219047060727982663387533885741120467504995778604734477391187) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (888080371611272736343713751745540643081822310599684938219047060727982663387533885741120467504995778604734477391187 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (68313874739328672026439519365041587929370946969206533709157466209844820260579529672393882115768906046518036722399 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat)) = N3.frac (68313874739328672026439519365041587929370946969206533709157466209844820260579529672393882115768906046518036722399) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-526640589449722200967623110221681096287160373645497990489707809815146824646322563358521782830837270122422091107179370799 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (68313874739328672026439519365041587929370946969206533709157466209844820260579529672393882115768906046518036722399 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) - (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat))) = N3.frac (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-526640589449722200967623110221681096287160373645497990489707809815146824646322563358521782830837270122422091107179370799 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (68313874739328672026439519365041587929370946969206533709157466209844820260579529672393882115768906046518036722399 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (-2486989868136081414013762383126940681823884084195892040265901880724625921429303186316147150749441375391981577423464551154032516366855039139489 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) + (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat))) = N3.frac (-2486989868136081414013762383126940681823884084195892040265901880724625921429303186316147150749441375391981577423464551154032516366855039139489) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-9319348271 : Int) * 68719476736 - (-582459267 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS004G008082P05AtanUp - q11EdgeS004G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-2486989868136081414013762383126940681823884084195892040265901880724625921429303186316147150749441375391981577423464551154032516366855039139489 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 468 : Nat) : Int)) * (((385 * 2 ^ 468 : Nat) : Int) : Int) = (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929 : Int) * ((385 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) + (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P05AtanUp - q11EdgeS004G008082P05AtanDown)) = N3.frac (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929) (((385 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082P05AtanSeries.lo = N3.frac (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c044d908eac51f76
  have hBridge53 : q11EdgeS004G008082P05AtanSeries.hi = N3.frac (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecffab9033de2851
  have hInt54 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) - (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat))) = q11EdgeS004G008082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929 : Int) * ((385 * 2 ^ 468 : Nat) : Int) = (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929 : Int) * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082P05AtanDown * q11EdgeS004G008082P05AtanH0) + (((-q11EdgeS004G008082P05AtanDown) * q11EdgeS004G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P05AtanUp - q11EdgeS004G008082P05AtanDown)) = q11EdgeS004G008082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c26a82d934dd6b7e : q11EdgeS004G008082P05AtanShifted.lo = N3.frac (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52515a7a7f7d0629 : q11EdgeS004G008082P05AtanShifted.hi = N3.frac (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanShifted_exact : atanS q11EdgeS004G008082P05AtanReduced = q11EdgeS004G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P05AtanReduced q11EdgeS004G008082P05AtanRatio q11EdgeS004G008082P05AtanIndex q11EdgeS004G008082P05AtanSeries q11EdgeS004G008082P05AtanShifted
    q11EdgeS004G008082P05AtanIndex_exact q11EdgeS004G008082P05AtanRatio_exact q11EdgeS004G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P05AtanSeries.lo = N3.frac (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c044d908eac51f76
  have hBridge9 : q11EdgeS004G008082P05AtanSeries.hi = N3.frac (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929) (((385 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ecffab9033de2851
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (-2486989868136081414013762435728624231106961544554321951347924586340255087718334142367396132329952976038219425166753780296090172185743315386719 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) = (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409 : Int) * 1000000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P05AtanSeries.lo) = N3.frac (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 468 : Nat) : Int) + (-2486989867869211955954633952892518316600112277740134971760979535364467261795145885439855684531843838804458143031590647098997422578316276448929 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083 : Int) * 1000000000000000000000 * ((385 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P05AtanSeries.hi) = N3.frac (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P05AtanShifted.lo = N3.frac (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c26a82d934dd6b7e
  have hBridge21 : q11EdgeS004G008082P05AtanShifted.hi = N3.frac (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52515a7a7f7d0629
  have hInt22 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) = (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P05AtanSeries.lo) = q11EdgeS004G008082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P05AtanSeries.hi) = q11EdgeS004G008082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_488cb7f554eb1e60 : q11EdgeS004G008082P05AtanPositive.lo = N3.frac (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68dfe8d71d834dc5 : q11EdgeS004G008082P05AtanPositive.hi = N3.frac (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P05AtanPositive_exact : atanP q11EdgeS004G008082P05AtanMagnitude = q11EdgeS004G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P05AtanMagnitude q11EdgeS004G008082P05AtanReduced q11EdgeS004G008082P05AtanShifted q11EdgeS004G008082P05AtanPositive
    q11EdgeS004G008082P05AtanReduced_exact q11EdgeS004G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05AtanMagnitude = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt7 : (1 : Int) * 27435281309375000000 < (56053305446582664877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28618024137207664876 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P05AtanShifted.lo = N3.frac (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c26a82d934dd6b7e
  have hBridge24 : q11EdgeS004G008082P05AtanShifted.hi = N3.frac (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_52515a7a7f7d0629
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) - (2547441614953188991293648780732519230401198086914629180746776188867119566134774769971327239252494695758090805363006052759784581378507884083802191546550674083 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) = (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P05AtanShifted.hi) = N3.frac (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) - (12737208074740494301641836036701079087292537270008204851011570827501524483912302733813591620920806784296121745377675342378077115407524054627877927633039987409 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) = (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P05AtanShifted.lo) = N3.frac (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P05AtanPositive.lo = N3.frac (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488cb7f554eb1e60
  have hBridge46 : q11EdgeS004G008082P05AtanPositive.hi = N3.frac (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68dfe8d71d834dc5
  have hInt47 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) = (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P05AtanShifted.hi) = q11EdgeS004G008082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) = (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P05AtanShifted.lo) = q11EdgeS004G008082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P05AtanValue_exact : atanI q11EdgeS004G008082P05AtanArgument = q11EdgeS004G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P05AtanArgument q11EdgeS004G008082P05AtanMagnitude q11EdgeS004G008082P05AtanPositive q11EdgeS004G008082P05AtanValue
    q11EdgeS004G008082P05AtanMagnitude_exact q11EdgeS004G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05AtanArgument = N3.frac (56053305446582664877) (27435281309375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27435281309375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27435281309374999999 rfl
  have hInt7 : (0 : Int) * 27435281309375000000 ≤ (56053305446582664877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56053305446582664877 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P05AtanPositive.lo = N3.frac (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493) (((7343292236328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_488cb7f554eb1e60
  have hBridge10 : q11EdgeS004G008082P05AtanPositive.hi = N3.frac (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751) (((36716461181640625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_68dfe8d71d834dc5
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1226642014002 : Int) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) ≤ (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3133054896559252778274980507908865634528197612532681249449272766871140076347488498828918486811289521696605315454353729002474381746086501921800260128046317568 rfl
  have hInt13 : (6243768491924685733086882954599873323146895838953200470703926452804924586791573429596309689140631924627286067150921159241838554724697980485104443691235974493 : Int) * 1099511627776 < ((1226642014002 : Int)+1) * ((7343292236328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2463603280516920278954812812828769279994840864759667814718201766819782442125675510782752603684689933121266100913895841085742050794246349278199739871953682431 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P05AtanPositive.lo) = N3.frac (1226642014002) 1099511627776 := root129_rdn_cert (1226642014002 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1226642014004 : Int)-1) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) < (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15665274667403991678547712071831685060969770963686810068243494678631498723382870851966905361413819062772412457465518894602533275697188447379393340513007435775 rfl
  have hInt17 : (31218842459648879320400739094387788006878677192349384279105018342791005007323625127366866084006655417871054394454360204000485350517711507468860659369401576751 : Int) * 1099511627776 ≤ (1226642014004 : Int) * ((36716461181640625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12318016217976873607601254531856489511645421422774935252593877989823113868982949196091450091066078211316944624375728955838548887004475808620606659486992564224 rfl
  have hBridge18 : (rup q11EdgeS004G008082P05AtanPositive.hi) = N3.frac (1226642014004) 1099511627776 := root129_rup_cert (1226642014004 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P05AtanValue.lo = N3.frac (613321007001) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G008082P05AtanValue.hi = N3.frac (306660503501) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1226642014002 : Int) * 549755813888 = (613321007001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P05AtanPositive.lo) = q11EdgeS004G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1226642014004 : Int) * 274877906944 = (306660503501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P05AtanPositive.hi) = q11EdgeS004G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P05 : EV := ⟨⟨((-27161745741 : Rat) / 274877906944), ((-6790436435 : Rat) / 68719476736)⟩, ⟨((416295803995 : Rat) / 1099511627776), ((104073950999 : Rat) / 274877906944)⟩, ⟨((613321007001 : Rat) / 549755813888), ((306660503501 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G008082P05AtU_exact : edge q11EdgeS004G008082P05U q11EdgeS004G008082Y = q11EdgeS004G008082P05 := by
  refine q11Edge082_exact q11EdgeS004G008082P05U q11EdgeS004G008082Y q11EdgeS004G008082P05LogArgument q11EdgeS004G008082P05AtanArgument q11EdgeS004G008082P05LogValue q11EdgeS004G008082P05AtanValue q11EdgeS004G008082P05
    q11EdgeS004G008082P05LogArgument_exact q11EdgeS004G008082P05AtanArgument_exact q11EdgeS004G008082P05LogValue_exact q11EdgeS004G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P05U = N3.frac (56053305446582664877) (42736911874187802500) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (42736911874187802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42736911874187802499 rfl
  have hInt18 : (0 : Int) * 42736911874187802500 ≤ (56053305446582664877 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56053305446582664877 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P05LogValue.lo = N3.frac (416295803995) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G008082P05LogValue.hi = N3.frac (104073950999) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (416295803995 : Int) * (1099511627776 : Int) = (416295803995 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) = N3.frac (416295803995) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (104073950999 : Int) * (274877906944 : Int) = (104073950999 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) = N3.frac (104073950999) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P05AtanValue.lo = N3.frac (613321007001) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G008082P05AtanValue.hi = N3.frac (306660503501) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((416295803995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-683215823781 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-683215823781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56053305446582664877 : Int) * (-683215823781 : Int) * (46989731540907693644699402240000 : Int) = (-38296505256334989475253810039937 : Int) * 42736911874187802500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-38296505256334989475253810039937) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (613321007001 : Int) * (587371644261346170558742528 : Int) = (420665859000539720548359375 : Int) * 17094764749675121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.lo) = N3.frac (420665859000539720548359375) (587371644261346170558742528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (587371644261346170558742528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (46989731540907693644699402240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-38296505256334989475253810039937 : Int) * 587371644261346170558742528 + (420665859000539720548359375 : Int) * 46989731540907693644699402240000) * (46989731540907693644699402240000 : Int) = (-4643236536291811831385060039937 : Int) * 46989731540907693644699402240000 * 587371644261346170558742528 := rfl
  have hBridge57 : ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.lo)) = N3.frac (-4643236536291811831385060039937) (46989731540907693644699402240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((104073950999 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-170803955945 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-170803955945) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (42736911874187802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2349486577045384682234970112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (56053305446582664877 : Int) * (-170803955945 : Int) * (2349486577045384682234970112000 : Int) = (-1914825262813946808490361368753 : Int) * 42736911874187802500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1914825262813946808490361368753) (2349486577045384682234970112000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (306660503501 : Int) * (293685822130673085279371264 : Int) = (210332929500612801290546875 : Int) * 17094764749675121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.hi) = N3.frac (210332929500612801290546875) (293685822130673085279371264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2349486577045384682234970112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (293685822130673085279371264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2349486577045384682234970112000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1914825262813946808490361368753 : Int) * 293685822130673085279371264 + (210332929500612801290546875 : Int) * 2349486577045384682234970112000) * (2349486577045384682234970112000 : Int) = (-232161826809044398165986368753 : Int) * 2349486577045384682234970112000 * 293685822130673085279371264 := rfl
  have hBridge77 : ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.hi)) = N3.frac (-232161826809044398165986368753) (2349486577045384682234970112000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (46989731540907693644699402240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-108646982964 : Int) * 46989731540907693644699402240000 ≤ (-4643236536291811831385060039937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40725534845704014911641000869888 rfl
  have hInt80 : (-4643236536291811831385060039937 : Int) * 1099511627776 < ((-108646982964 : Int)+1) * 46989731540907693644699402240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6264196695203678733058401370111 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.lo))) = N3.frac (-108646982964) 1099511627776 := root129_rdn_cert (-108646982964 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2349486577045384682234970112000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-108646982960 : Int)-1) * 2349486577045384682234970112000 < (-232161826809044398165986368753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085921147935255812569848348671 rfl
  have hInt84 : (-232161826809044398165986368753 : Int) * 1099511627776 ≤ (-108646982960 : Int) * 2349486577045384682234970112000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1263565429110128869665121763328 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.hi))) = N3.frac (-108646982960) 1099511627776 := root129_rup_cert (-108646982960 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P05.g.lo = N3.frac (-27161745741) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-108646982964 : Int) * 274877906944 = (-27161745741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.lo))) = q11EdgeS004G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P05.g.hi = N3.frac (-6790436435) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-108646982960 : Int) * 68719476736 = (-6790436435 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P05AtanValue.hi))) = q11EdgeS004G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P05.l.lo = N3.frac (416295803995) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (416295803995 : Int) * 1099511627776 = (416295803995 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.lo) = q11EdgeS004G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P05.l.hi = N3.frac (104073950999) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (104073950999 : Int) * 274877906944 = (104073950999 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P05LogValue.hi) = q11EdgeS004G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P05.a.lo = N3.frac (613321007001) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (613321007001 : Int) * 549755813888 = (613321007001 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G008082P05AtanValue.lo = q11EdgeS004G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P05.a.hi = N3.frac (306660503501) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (306660503501 : Int) * 274877906944 = (306660503501 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G008082P05AtanValue.hi = q11EdgeS004G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P05_exact : edge (q11EdgeS004G008082X - pinnedEdge 5) q11EdgeS004G008082Y = q11EdgeS004G008082P05 := by
  rw [q11EdgeS004G008082P05U_exact]
  exact q11EdgeS004G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
