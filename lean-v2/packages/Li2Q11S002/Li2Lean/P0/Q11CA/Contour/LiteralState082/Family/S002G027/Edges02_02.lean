/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P02U : Rat := ((9509798354007021311989 : Rat) / 5034145872028573805000)
def q11EdgeS002G027082P02LogArgument : Rat := ((91331586571399871292394374631034046875136121 : Rat) / 25342624660862329788976982382332178025000000)
def q11EdgeS002G027082P02AtanArgument : Rat := ((9509798354007021311989 : Rat) / 946214477550000000000)
theorem q11EdgeS002G027082P02U_exact : q11EdgeS002G027082X - pinnedEdge 2 = q11EdgeS002G027082P02U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (16 : Int) * 5034145872028573805000) * (5034145872028573805000 : Int) = (9509798354007021311989 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 2) = N3.frac (9509798354007021311989) (5034145872028573805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P02U = N3.frac (9509798354007021311989) (5034145872028573805000) := rfl
  have hInt9 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9509798354007021311989 : Int) * 5034145872028573805000 = (9509798354007021311989 : Int) * 5034145872028573805000 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 2) = q11EdgeS002G027082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P02LogArgument_exact : q11EdgeS002G027082P02U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P02LogArgument := by
  have hBridge1 : q11EdgeS002G027082P02U = N3.frac (9509798354007021311989) (5034145872028573805000) := rfl
  have hInt2 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9509798354007021311989 : Int) * (9509798354007021311989 : Int) * (25342624660862329788976982382332178025000000 : Int) = (90436264733874651838391874631034046875136121 : Int) * 5034145872028573805000 * 5034145872028573805000 := rfl
  have hBridge6 : (q11EdgeS002G027082P02U * q11EdgeS002G027082P02U) = N3.frac (90436264733874651838391874631034046875136121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02U ^ 2) = (q11EdgeS002G027082P02U * q11EdgeS002G027082P02U) := pow_two q11EdgeS002G027082P02U
  have hBridge8 : (q11EdgeS002G027082P02U ^ 2) = N3.frac (90436264733874651838391874631034046875136121) (25342624660862329788976982382332178025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90436264733874651838391874631034046875136121 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 25342624660862329788976982382332178025000000) * (25342624660862329788976982382332178025000000 : Int) = (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P02U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P02LogArgument = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := rfl
  have hInt23 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 = (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P02U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P02AtanArgument_exact : q11EdgeS002G027082P02U / q11EdgeS002G027082Y = q11EdgeS002G027082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P02U = N3.frac (9509798354007021311989) (5034145872028573805000) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9509798354007021311989 : Int) * 1006829174405714761 * (946214477550000000000 : Int) = (9509798354007021311989 : Int) * 5034145872028573805000 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P02U / q11EdgeS002G027082Y) = N3.frac (9509798354007021311989) (946214477550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P02AtanArgument = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hInt10 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9509798354007021311989 : Int) * 946214477550000000000 = (9509798354007021311989 : Int) * 946214477550000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P02U / q11EdgeS002G027082Y) = q11EdgeS002G027082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P02LogK : Int := 2
def q11EdgeS002G027082P02LogDown : Rat := ((990624913187 : Rat) / 1099511627776)
def q11EdgeS002G027082P02LogUp : Rat := ((247656228297 : Rat) / 274877906944)
def q11EdgeS002G027082P02LogY : Rat := ((-108886714589 : Rat) / 2090136540963)
theorem q11EdgeS002G027082P02LogK_exact : logRed q11EdgeS002G027082P02LogArgument = q11EdgeS002G027082P02LogK := by
  have hBridge1 : q11EdgeS002G027082P02LogArgument = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := rfl
  have hInt2 : (25342624660862329788976982382332178025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1432128155739516761436715448101330251750281 : Int) * 91331586571399871292394374631034046875136121 + (-5161207190952898319551246009694600642278015 : Int) * 25342624660862329788976982382332178025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P02LogArgument.num = (91331586571399871292394374631034046875136121 : Int) ∧ q11EdgeS002G027082P02LogArgument.den = (25342624660862329788976982382332178025000000 : Nat) := N3.canonical hInt2 (1432128155739516761436715448101330251750281) (-5161207190952898319551246009694600642278015) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91331586571399871292394374631034046875136121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91331586571399871292394374631034046875136121 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91331586571399871292394374631034046875136121 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25342624660862329788976982382332178025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25342624660862329788976982382332178025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25342624660862329788976982382332178025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91331586571399871292394374631034046875136121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P02LogArgument / pow2z (2 : Int)) = N3.frac (91331586571399871292394374631034046875136121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101370498643449319155907929529328712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101370498643449319155907929529328712099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91331586571399871292394374631034046875136121 : Int) * 3 ≤ (4 : Int) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131487234859597662746448594224212707774591637 rfl
  have hBridge42 : (q11EdgeS002G027082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101370498643449319155907929529328712100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101370498643449319155907929529328712099999999 rfl
  have hInt45 : (2 : Int) * 101370498643449319155907929529328712100000000 ≤ (91331586571399871292394374631034046875136121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71253762427300975565367264834444716425408363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91331586571399871292394374631034046875136121 : Int) - (Nat.log2 25342624660862329788976982382332178025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G027082P02LogDown_exact : rdn (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK) = q11EdgeS002G027082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogArgument = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91331586571399871292394374631034046875136121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK) = N3.frac (91331586571399871292394374631034046875136121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990624913187 : Int) * 101370498643449319155907929529328712100000000 ≤ (91331586571399871292394374631034046875136121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94652276641882890957635091308586159584496896 rfl
  have hInt18 : (91331586571399871292394374631034046875136121 : Int) * 1099511627776 < ((990624913187 : Int)+1) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6718222001566428198272838220742552515503103 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK)) = N3.frac (990624913187) 1099511627776 := root129_rdn_cert (990624913187 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P02LogDown = N3.frac (990624913187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990624913187 : Int) * 1099511627776 = (990624913187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK)) = q11EdgeS002G027082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P02LogUp_exact : rup (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK) = q11EdgeS002G027082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogArgument = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := rfl
  have hInt10 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101370498643449319155907929529328712100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91331586571399871292394374631034046875136121 : Int) * 1 * (101370498643449319155907929529328712100000000 : Int) = (91331586571399871292394374631034046875136121 : Int) * 25342624660862329788976982382332178025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK) = N3.frac (91331586571399871292394374631034046875136121) (101370498643449319155907929529328712100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101370498643449319155907929529328712100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990624913188 : Int)-1) * 101370498643449319155907929529328712100000000 < (91331586571399871292394374631034046875136121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94652276641882890957635091308586159584496895 rfl
  have hInt18 : (91331586571399871292394374631034046875136121 : Int) * 1099511627776 ≤ (990624913188 : Int) * 101370498643449319155907929529328712100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6718222001566428198272838220742552515503104 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK)) = N3.frac (990624913188) 1099511627776 := root129_rup_cert (990624913188 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P02LogUp = N3.frac (247656228297) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990624913188 : Int) * 274877906944 = (247656228297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P02LogArgument / pow2z q11EdgeS002G027082P02LogK)) = q11EdgeS002G027082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P02LogY_exact : logCoordinate q11EdgeS002G027082P02LogDown = q11EdgeS002G027082P02LogY := by
  have hBridge1 : q11EdgeS002G027082P02LogDown = N3.frac (990624913187) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((990624913187 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108886714589 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P02LogDown - (1 : Rat)) = N3.frac (-108886714589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((990624913187 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090136540963 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P02LogDown + (1 : Rat)) = N3.frac (2090136540963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-108886714589 : Int) * 1099511627776 * (2090136540963 : Int) = (-108886714589 : Int) * 1099511627776 * (2090136540963 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P02LogDown - (1 : Rat)) / (q11EdgeS002G027082P02LogDown + (1 : Rat))) = N3.frac (-108886714589) (2090136540963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P02LogDown = ((q11EdgeS002G027082P02LogDown - (1 : Rat)) / (q11EdgeS002G027082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P02LogDown = N3.frac (-108886714589) (2090136540963) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt23 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-108886714589 : Int) * 2090136540963 = (-108886714589 : Int) * 2090136540963 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P02LogDown = q11EdgeS002G027082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P02LogH0 : Rat := ((204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516 : Rat) / 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955)
def q11EdgeS002G027082P02LogH1 : Rat := ((15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841 : Rat) / 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195)
def q11EdgeS002G027082P02LogH2 : Rat := ((2144175223049708620423164274540625625732953843029923516712634078518964244256 : Rat) / 10700089793194515385705210637196314572838361236071784918559499095615652399155)
def q11EdgeS002G027082P02LogH3 : Rat := ((70127418930452848275255068145605631781976773252685 : Rat) / 489855628008732017413782656653114972705626863408799)
def q11EdgeS002G027082P02LogH4 : Rat := ((1783780933632681387244124 : Rat) / 16018459452852173448880353)
def q11EdgeS002G027082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P02LogP1 : Rat := ((11856316613986345438921 : Rat) / 4368670759868774576967369)
def q11EdgeS002G027082P02LogP2 : Rat := ((140572243651088639397244535514026260141644241 : Rat) / 19085284208132416262874648960510972962556890782161)
def q11EdgeS002G027082P02LogP3 : Rat := ((1666669027865738802185259472444169896895187351615405949519776903961 : Rat) / 83377323063853366641858784185945308359779438203156765599164928017784304409)
def q11EdgeS002G027082P02LogP4 : Rat := ((19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081 : Rat) / 364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921)
def q11EdgeS002G027082P02LogP5 : Rat := ((234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601 : Rat) / 1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849)
def q11EdgeS002G027082P02LogP6 : Rat := ((2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521 : Rat) / 6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281)
theorem q11EdgeS002G027082P02LogH6_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 6 0 = q11EdgeS002G027082P02LogH6 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P02LogH5_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 5 1 = q11EdgeS002G027082P02LogH5 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4368670759868774576967369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH6)) = q11EdgeS002G027082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 5 0 q11EdgeS002G027082P02LogH6 q11EdgeS002G027082P02LogH5 q11EdgeS002G027082P02LogH6_exact hBridge32
theorem q11EdgeS002G027082P02LogH4_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 4 2 = q11EdgeS002G027082P02LogH4 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH4 = N3.frac (1783780933632681387244124) (16018459452852173448880353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48055378358556520346641059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (1 : Int) * (48055378358556520346641059 : Int) = (11856316613986345438921 : Int) * 4368670759868774576967369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH5) = N3.frac (11856316613986345438921) (48055378358556520346641059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48055378358556520346641059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16018459452852173448880353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48055378358556520346641059 + (11856316613986345438921 : Int) * 9) * (16018459452852173448880353 : Int) = (1783780933632681387244124 : Int) * 9 * 48055378358556520346641059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH5)) = N3.frac (1783780933632681387244124) (16018459452852173448880353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16018459452852173448880353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16018459452852173448880353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1783780933632681387244124 : Int) * 16018459452852173448880353 = (1783780933632681387244124 : Int) * 16018459452852173448880353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH5)) = q11EdgeS002G027082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 4 1 q11EdgeS002G027082P02LogH5 q11EdgeS002G027082P02LogH4 q11EdgeS002G027082P02LogH5_exact hBridge32
theorem q11EdgeS002G027082P02LogH3_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 3 3 = q11EdgeS002G027082P02LogH3 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH3 = N3.frac (70127418930452848275255068145605631781976773252685) (489855628008732017413782656653114972705626863408799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH4 = N3.frac (1783780933632681387244124) (16018459452852173448880353) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16018459452852173448880353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69979375429818859630540379521873567529375266201257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (1783780933632681387244124 : Int) * (69979375429818859630540379521873567529375266201257 : Int) = (21149071519141234959241231961723464657358150204 : Int) * 4368670759868774576967369 * 16018459452852173448880353 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH4) = N3.frac (21149071519141234959241231961723464657358150204) (69979375429818859630540379521873567529375266201257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69979375429818859630540379521873567529375266201257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489855628008732017413782656653114972705626863408799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69979375429818859630540379521873567529375266201257 + (21149071519141234959241231961723464657358150204 : Int) * 7) * (489855628008732017413782656653114972705626863408799 : Int) = (70127418930452848275255068145605631781976773252685 : Int) * 7 * 69979375429818859630540379521873567529375266201257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH4)) = N3.frac (70127418930452848275255068145605631781976773252685) (489855628008732017413782656653114972705626863408799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489855628008732017413782656653114972705626863408799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489855628008732017413782656653114972705626863408799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70127418930452848275255068145605631781976773252685 : Int) * 489855628008732017413782656653114972705626863408799 = (70127418930452848275255068145605631781976773252685 : Int) * 489855628008732017413782656653114972705626863408799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH4)) = q11EdgeS002G027082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 3 2 q11EdgeS002G027082P02LogH4 q11EdgeS002G027082P02LogH3 q11EdgeS002G027082P02LogH4_exact hBridge32
theorem q11EdgeS002G027082P02LogH2_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 2 4 = q11EdgeS002G027082P02LogH2 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH2 = N3.frac (2144175223049708620423164274540625625732953843029923516712634078518964244256) (10700089793194515385705210637196314572838361236071784918559499095615652399155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH3 = N3.frac (70127418930452848275255068145605631781976773252685) (489855628008732017413782656653114972705626863408799) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489855628008732017413782656653114972705626863408799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2140017958638903077141042127439262914567672247214356983711899819123130479831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (70127418930452848275255068145605631781976773252685 : Int) * (2140017958638903077141042127439262914567672247214356983711899819123130479831 : Int) = (831452882161108656424429420272542233056319163113306600146851879166752885 : Int) * 4368670759868774576967369 * 489855628008732017413782656653114972705626863408799 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH3) = N3.frac (831452882161108656424429420272542233056319163113306600146851879166752885) (2140017958638903077141042127439262914567672247214356983711899819123130479831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2140017958638903077141042127439262914567672247214356983711899819123130479831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10700089793194515385705210637196314572838361236071784918559499095615652399155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2140017958638903077141042127439262914567672247214356983711899819123130479831 + (831452882161108656424429420272542233056319163113306600146851879166752885 : Int) * 5) * (10700089793194515385705210637196314572838361236071784918559499095615652399155 : Int) = (2144175223049708620423164274540625625732953843029923516712634078518964244256 : Int) * 5 * 2140017958638903077141042127439262914567672247214356983711899819123130479831 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH3)) = N3.frac (2144175223049708620423164274540625625732953843029923516712634078518964244256) (10700089793194515385705210637196314572838361236071784918559499095615652399155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10700089793194515385705210637196314572838361236071784918559499095615652399155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10700089793194515385705210637196314572838361236071784918559499095615652399155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2144175223049708620423164274540625625732953843029923516712634078518964244256 : Int) * 10700089793194515385705210637196314572838361236071784918559499095615652399155 = (2144175223049708620423164274540625625732953843029923516712634078518964244256 : Int) * 10700089793194515385705210637196314572838361236071784918559499095615652399155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH3)) = q11EdgeS002G027082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 2 3 q11EdgeS002G027082P02LogH3 q11EdgeS002G027082P02LogH2 q11EdgeS002G027082P02LogH3_exact hBridge32
theorem q11EdgeS002G027082P02LogH1_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 1 5 = q11EdgeS002G027082P02LogH1 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH1 = N3.frac (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841) (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH2 = N3.frac (2144175223049708620423164274540625625732953843029923516712634078518964244256) (10700089793194515385705210637196314572838361236071784918559499095615652399155) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10700089793194515385705210637196314572838361236071784918559499095615652399155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (2144175223049708620423164274540625625732953843029923516712634078518964244256 : Int) * (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) = (25422020320342138292634971603676555900918600879137387077956570219763325143928252790050989373087776 : Int) * 4368670759868774576967369 * 10700089793194515385705210637196314572838361236071784918559499095615652399155 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH2) = N3.frac (25422020320342138292634971603676555900918600879137387077956570219763325143928252790050989373087776) (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 + (25422020320342138292634971603676555900918600879137387077956570219763325143928252790050989373087776 : Int) * 3) * (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) = (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841 : Int) * 3 * 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH2)) = N3.frac (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841) (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841 : Int) * 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 = (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841 : Int) * 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH2)) = q11EdgeS002G027082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 1 4 q11EdgeS002G027082P02LogH2 q11EdgeS002G027082P02LogH1 q11EdgeS002G027082P02LogH2_exact hBridge32
theorem q11EdgeS002G027082P02LogH0_exact : hsum (q11EdgeS002G027082P02LogY ^ 2) 0 6 = q11EdgeS002G027082P02LogH0 := by
  have hBridge1 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt2 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge6 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge8 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P02LogH0 = N3.frac (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516) (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P02LogH1 = N3.frac (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841) (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195) := rfl
  have hInt19 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11856316613986345438921 : Int) * (15607145156153409654393097724120210957034154032939181663765707776708195192258761839893679632372478841 : Int) * (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) = (185043254411798186501325366908592026869518865314120734910737660682534211189949754844588090407375490451505476095986930370561 : Int) * 4368670759868774576967369 * 46745169407499202548301388257549603203399706296180132830063253619465295601344500761310885928998173195 := rfl
  have hBridge23 : ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH1) = N3.frac (185043254411798186501325366908592026869518865314120734910737660682534211189949754844588090407375490451505476095986930370561) (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 + (185043254411798186501325366908592026869518865314120734910737660682534211189949754844588090407375490451505476095986930370561 : Int) * 1) * (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) = (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516 : Int) * 1 * 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH1)) = N3.frac (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516) (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516 : Int) * 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 = (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516 : Int) * 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P02LogY ^ 2) * q11EdgeS002G027082P02LogH1)) = q11EdgeS002G027082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 0 5 q11EdgeS002G027082P02LogH1 q11EdgeS002G027082P02LogH0 q11EdgeS002G027082P02LogH1_exact hBridge32
theorem q11EdgeS002G027082P02LogP0_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P02LogP0 := by
  have hBridge1 : q11EdgeS002G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P02LogP1_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P02LogP1 := by
  have hBridge1 : q11EdgeS002G027082P02LogP1 = N3.frac (11856316613986345438921) (4368670759868774576967369) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11856316613986345438921 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 1 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP0 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11856316613986345438921 : Int) * 4368670759868774576967369 = (11856316613986345438921 : Int) * 4368670759868774576967369 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP0 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 0 q11EdgeS002G027082P02LogP0 q11EdgeS002G027082P02LogP1 q11EdgeS002G027082P02LogP0_exact hBridge19
theorem q11EdgeS002G027082P02LogP2_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P02LogP2 := by
  have hBridge1 : q11EdgeS002G027082P02LogP2 = N3.frac (140572243651088639397244535514026260141644241) (19085284208132416262874648960510972962556890782161) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP1 = N3.frac (11856316613986345438921) (4368670759868774576967369) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19085284208132416262874648960510972962556890782161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11856316613986345438921 : Int) * (11856316613986345438921 : Int) * (19085284208132416262874648960510972962556890782161 : Int) = (140572243651088639397244535514026260141644241 : Int) * 4368670759868774576967369 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP1 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (140572243651088639397244535514026260141644241) (19085284208132416262874648960510972962556890782161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19085284208132416262874648960510972962556890782161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19085284208132416262874648960510972962556890782161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (140572243651088639397244535514026260141644241 : Int) * 19085284208132416262874648960510972962556890782161 = (140572243651088639397244535514026260141644241 : Int) * 19085284208132416262874648960510972962556890782161 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP1 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 1 q11EdgeS002G027082P02LogP1 q11EdgeS002G027082P02LogP2 q11EdgeS002G027082P02LogP1_exact hBridge19
theorem q11EdgeS002G027082P02LogP3_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P02LogP3 := by
  have hBridge1 : q11EdgeS002G027082P02LogP3 = N3.frac (1666669027865738802185259472444169896895187351615405949519776903961) (83377323063853366641858784185945308359779438203156765599164928017784304409) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP2 = N3.frac (140572243651088639397244535514026260141644241) (19085284208132416262874648960510972962556890782161) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (19085284208132416262874648960510972962556890782161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83377323063853366641858784185945308359779438203156765599164928017784304409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (140572243651088639397244535514026260141644241 : Int) * (11856316613986345438921 : Int) * (83377323063853366641858784185945308359779438203156765599164928017784304409 : Int) = (1666669027865738802185259472444169896895187351615405949519776903961 : Int) * 19085284208132416262874648960510972962556890782161 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP2 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (1666669027865738802185259472444169896895187351615405949519776903961) (83377323063853366641858784185945308359779438203156765599164928017784304409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83377323063853366641858784185945308359779438203156765599164928017784304409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83377323063853366641858784185945308359779438203156765599164928017784304409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1666669027865738802185259472444169896895187351615405949519776903961 : Int) * 83377323063853366641858784185945308359779438203156765599164928017784304409 = (1666669027865738802185259472444169896895187351615405949519776903961 : Int) * 83377323063853366641858784185945308359779438203156765599164928017784304409 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP2 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 2 q11EdgeS002G027082P02LogP2 q11EdgeS002G027082P02LogP3 q11EdgeS002G027082P02LogP2_exact hBridge19
theorem q11EdgeS002G027082P02LogP4_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P02LogP4 := by
  have hBridge1 : q11EdgeS002G027082P02LogP4 = N3.frac (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081) (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP3 = N3.frac (1666669027865738802185259472444169896895187351615405949519776903961) (83377323063853366641858784185945308359779438203156765599164928017784304409) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (83377323063853366641858784185945308359779438203156765599164928017784304409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1666669027865738802185259472444169896895187351615405949519776903961 : Int) * (11856316613986345438921 : Int) * (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 : Int) = (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081 : Int) * 83377323063853366641858784185945308359779438203156765599164928017784304409 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP3 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081) (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081 : Int) * 364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 = (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081 : Int) * 364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP3 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 3 q11EdgeS002G027082P02LogP3 q11EdgeS002G027082P02LogP4 q11EdgeS002G027082P02LogP3_exact hBridge19
theorem q11EdgeS002G027082P02LogP5_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P02LogP5 := by
  have hBridge1 : q11EdgeS002G027082P02LogP5 = N3.frac (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601) (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP4 = N3.frac (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081) (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19760555685101030287694081105554787811857124578325788829491995418151188923600411008466081 : Int) * (11856316613986345438921 : Int) * (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 : Int) = (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601 : Int) * 364248073305188591285465363045841063922595113996208827247246132099729576114372733205019890355829921 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP4 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601) (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601 : Int) * 1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 = (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601 : Int) * 1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP4 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 4 q11EdgeS002G027082P02LogP4 q11EdgeS002G027082P02LogP5 q11EdgeS002G027082P02LogP4_exact hBridge19
theorem q11EdgeS002G027082P02LogP6_exact : (q11EdgeS002G027082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P02LogP6 := by
  have hBridge1 : q11EdgeS002G027082P02LogP6 = N3.frac (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521) (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281) := rfl
  have hBridge2 : q11EdgeS002G027082P02LogP5 = N3.frac (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601) (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849) := rfl
  have hBridge3 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hInt4 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge8 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge10 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge9.trans hBridge8
  have hInt11 : (1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234287404670865675953947340852903570648443754635913906535785496853104664030757596182491120739065129910885738601 : Int) * (11856316613986345438921 : Int) * (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 : Int) = (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521 : Int) * 1591279907186915347526109184664919480626157095568542831600191542910521913566248794946285946123237193913239554058517330847849 * 4368670759868774576967369 := rfl
  have hBridge15 : (q11EdgeS002G027082P02LogP5 * (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521) (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521 : Int) * 6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 = (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521 : Int) * 6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 := rfl
  have hBridge19 : (q11EdgeS002G027082P02LogP5 * (q11EdgeS002G027082P02LogY ^ 2)) = q11EdgeS002G027082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02LogY ^ 2) 5 q11EdgeS002G027082P02LogP5 q11EdgeS002G027082P02LogP6 q11EdgeS002G027082P02LogP5_exact hBridge19
def q11EdgeS002G027082P02LogPositive : QI := ⟨((1409583742049 : Rat) / 1099511627776), ((1409583742051 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P02LogPositive_exact : logPos q11EdgeS002G027082P02LogArgument q11EdgeS002G027082P02LogK = q11EdgeS002G027082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P02LogArgument q11EdgeS002G027082P02LogK q11EdgeS002G027082P02LogDown q11EdgeS002G027082P02LogUp q11EdgeS002G027082P02LogY q11EdgeS002G027082P02LogH0 q11EdgeS002G027082P02LogP6 q11EdgeS002G027082P02LogPositive
    q11EdgeS002G027082P02LogDown_exact q11EdgeS002G027082P02LogUp_exact q11EdgeS002G027082P02LogY_exact q11EdgeS002G027082P02LogH0_exact q11EdgeS002G027082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02LogDown = N3.frac (990624913187) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P02LogUp = N3.frac (247656228297) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G027082P02LogY = N3.frac (-108886714589) (2090136540963) := rfl
  have hBridge7 : q11EdgeS002G027082P02LogH0 = N3.frac (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516) (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955) := rfl
  have hBridge8 : q11EdgeS002G027082P02LogP6 = N3.frac (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521) (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (990624913187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990624913186 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090136540963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2090136540962 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-108886714589 : Int) * 1 < (0 : Int) * 2090136540963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108886714588 rfl
  have hBridge16 : q11EdgeS002G027082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G027082P02LogY) = N3.frac (108886714589) (2090136540963) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108886714589) (2090136540963))
  have hInt18 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-108886714589 : Int) * (204399298010065934452352004065573258707226346129943784123601985667532846452191878439617951176222815375983914913605711055844516 : Int) * (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) = (-22256368024614005053784834686450243061524414262872513528481278912014317695422578301118462519926310540914801268252645652618143654052843924 : Int) * 2090136540963 * 204214254755654136265850678698664666680356827264629663388691248006850312241001928684773363085815439885532409437509724125473955 := rfl
  have hBridge22 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0) = N3.frac (-22256368024614005053784834686450243061524414262872513528481278912014317695422578301118462519926310540914801268252645652618143654052843924) (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-22256368024614005053784834686450243061524414262872513528481278912014317695422578301118462519926310540914801268252645652618143654052843924 : Int) * (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) = (-44512736049228010107569669372900486123048828525745027056962557824028635390845156602236925039852621081829602536505291305236287308105687848 : Int) * 1 * 426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) = N3.frac (-44512736049228010107569669372900486123048828525745027056962557824028635390845156602236925039852621081829602536505291305236287308105687848) (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14530165225167683740428562446963062646209719536202976692571956611239266482770165800663035988180741013356016339197667083665186428357068356859183344996359123967603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108886714589 : Int) * (2777785648446926823898007430971283739262240837574409204249904596035931165262736414699384696794340816351996193592970157869282617489521 : Int) * (14530165225167683740428562446963062646209719536202976692571956611239266482770165800663035988180741013356016339197667083665186428357068356859183344996359123967603 : Int) = (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 2090136540963 * 6951778001294174554348622770417352216758915353665909886916615213156632356898716693871861506225874785606350349082338753572000711813416587311976839281 := rfl
  have hBridge32 : ((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) = N3.frac (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869) (14530165225167683740428562446963062646209719536202976692571956611239266482770165800663035988180741013356016339197667083665186428357068356859183344996359123967603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2090136540963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-108886714589 : Int) * (-108886714589 : Int) * (4368670759868774576967369 : Int) = (11856316613986345438921 : Int) * 2090136540963 * 2090136540963 := rfl
  have hBridge37 : (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) = N3.frac (11856316613986345438921) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G027082P02LogY ^ 2) = (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogY) := pow_two q11EdgeS002G027082P02LogY
  have hBridge39 : (q11EdgeS002G027082P02LogY ^ 2) = N3.frac (11856316613986345438921) (4368670759868774576967369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4368670759868774576967369 - (11856316613986345438921 : Int) * 1) * (4368670759868774576967369 : Int) = (4356814443254788231528448 : Int) * 1 * 4368670759868774576967369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2)) = N3.frac (4356814443254788231528448) (4368670759868774576967369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14530165225167683740428562446963062646209719536202976692571956611239266482770165800663035988180741013356016339197667083665186428357068356859183344996359123967603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4368670759868774576967369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14490731207629521399654613311521362888883619970906113483262347281331025495800795764215360882127550542722882655815436166071653724280228273716524404274368375422976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4356814443254788231528448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 4368670759868774576967369 * (14490731207629521399654613311521362888883619970906113483262347281331025495800795764215360882127550542722882655815436166071653724280228273716524404274368375422976 : Int) = (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 14530165225167683740428562446963062646209719536202976692571956611239266482770165800663035988180741013356016339197667083665186428357068356859183344996359123967603 * (4356814443254788231528448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))) = N3.frac (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869) (14490731207629521399654613311521362888883619970906113483262347281331025495800795764215360882127550542722882655815436166071653724280228273716524404274368375422976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14490731207629521399654613311521362888883619970906113483262347281331025495800795764215360882127550542722882655815436166071653724280228273716524404274368375422976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * (7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 : Int) = (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 1 * 14490731207629521399654613311521362888883619970906113483262347281331025495800795764215360882127550542722882655815436166071653724280228273716524404274368375422976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2)))) = N3.frac (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869) (7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G027082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G027082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G027082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((247656228297 : Int) * 1099511627776 - (990624913187 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990624913187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (990624913187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (990624913187 : Int) = (1 : Int) * 1099511627776 * (990624913187 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) / q11EdgeS002G027082P02LogDown) = N3.frac (1) (990624913187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-44512736049228010107569669372900486123048828525745027056962557824028635390845156602236925039852621081829602536505291305236287308105687848 : Int) * 7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 - (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665) * (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) = (-41557228141728161221649902717334919622294701755770716456562149171178145221932290416577557619506309764564096310841985631876716776609639771703572396223437839824203 : Int) * 426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 * 7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) = N3.frac (-41557228141728161221649902717334919622294701755770716456562149171178145221932290416577557619506309764564096310841985631876716776609639771703572396223437839824203) (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G027082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-41557228141728161221649902717334919622294701755770716456562149171178145221932290416577557619506309764564096310841985631876716776609639771703572396223437839824203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) * (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Int) = (48720769243564092681348011159746614111783610144691435188596860094555409099148229411579871400733150565662811092678434234999345766938512393262688504684617978032407049373396425381 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogK : Rat) * L2.lo)) = N3.frac (48720769243564092681348011159746614111783610144691435188596860094555409099148229411579871400733150565662811092678434234999345766938512393262688504684617978032407049373396425381) (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-44512736049228010107569669372900486123048828525745027056962557824028635390845156602236925039852621081829602536505291305236287308105687848 : Int) * 7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 + (302463953091860812187950599581971291571984311505545002073453967579043777580813771184509045713759691700513073692172132016706848740760332825321869 : Int) * 426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665) * (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) = (-41557228141728127950615062612645578947728747738928643538287883561227917141995856721762023729991479468569067797275898575438610637675117933950210912586827054418613 : Int) * 426835676050319809141088590955892872622348378917454333672442166080629679755924268042603805127786755252564974929347631288294522496647118665 * 7245365603814760699827306655760681444441809985453056741631173640665512747900397882107680441063775271361441327907718083035826862140114136858262202137184187711488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) = N3.frac (-41557228141728127950615062612645578947728747738928643538287883561227917141995856721762023729991479468569067797275898575438610637675117933950210912586827054418613) (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990624913187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-41557228141728127950615062612645578947728747738928643538287883561227917141995856721762023729991479468569067797275898575438610637675117933950210912586827054418613 : Int) * 990624913187 + (1 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) * (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) = (-41557228141325861560071956996787782409654574021045950773871353513952775141406828887546457541704418342488921245027931975223949227956635723922902519776300441242293 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 * 990624913187 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) / q11EdgeS002G027082P02LogDown)) = N3.frac (-41557228141325861560071956996787782409654574021045950773871353513952775141406828887546457541704418342488921245027931975223949227956635723922902519776300441242293) (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G027082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-41557228141325861560071956996787782409654574021045950773871353513952775141406828887546457541704418342488921245027931975223949227956635723922902519776300441242293 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840) * (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Int) = (48720769243602458966898599380053655364837383210912523659206467290946057590254729143550115472700364691210889621495712995575834843049624323815610832802231766030255449702518039899 : Int) * 398495108209811838490501866066837479444299549199918120789714550236603201134521883515922424258507639924879273034924494566970477417706277527204421117545130324131840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) / q11EdgeS002G027082P02LogDown)) + ((q11EdgeS002G027082P02LogK : Rat) * L2.hi)) = N3.frac (48720769243602458966898599380053655364837383210912523659206467290946057590254729143550115472700364691210889621495712995575834843049624323815610832802231766030255449702518039899) (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409583742049 : Int) * 38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 ≤ (48720769243564092681348011159746614111783610144691435188596860094555409099148229411579871400733150565662811092678434234999345766938512393262688504684617978032407049373396425381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30643717445007026779750818967611377956085191257051097762093394092683761702848033524949716443572646761994478267361809714472782032588090925098198417348497719960304500403030982656 rfl
  have hInt115 : (48720769243564092681348011159746614111783610144691435188596860094555409099148229411579871400733150565662811092678434234999345766938512393262688504684617978032407049373396425381 : Int) * 1099511627776 < ((1409583742049 : Int)+1) * 38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7359737546315665947385970932866744702100724613607597534166919917612411501051529646048134380641109792120747814002296899351154183547532770962403877339262664039695499596969017343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogK : Rat) * L2.lo))) = N3.frac (1409583742049) 1099511627776 := root129_rdn_cert (1409583742049 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409583742051 : Int)-1) * 38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 < (48720769243602458966898599380053655364837383210912523659206467290946057590254729143550115472700364691210889621495712995575834843049624323815610832802231766030255449702518039899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34824439531130416556699855726670010197154900804867945993278714523133368171259237518637959304667141576840746302204983330659880420029963931330706141076403967510505015354404634623 rfl
  have hInt119 : (48720769243602458966898599380053655364837383210912523659206467290946057590254729143550115472700364691210889621495712995575834843049624323815610832802231766030255449702518039899 : Int) * 1099511627776 ≤ (1409583742051 : Int) * 38003454991322692727136789900478122658185915870658695296260314010296173203899563170997850824213756554115226081364106613823936216135623696060602294687760384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3179015460192276170436934173808112461031015065790749302981599487162805032640325652359891519546614977274479779159123283164055796105659764729896153611356416489494984645595365376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) / q11EdgeS002G027082P02LogDown)) + ((q11EdgeS002G027082P02LogK : Rat) * L2.hi))) = N3.frac (1409583742051) 1099511627776 := root129_rup_cert (1409583742051 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G027082P02LogPositive.lo = N3.frac (1409583742049) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G027082P02LogPositive.hi = N3.frac (1409583742051) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409583742049 : Int) * 1099511627776 = (1409583742049 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogK : Rat) * L2.lo))) = q11EdgeS002G027082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409583742051 : Int) * 1099511627776 = (1409583742051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G027082P02LogY * q11EdgeS002G027082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G027082P02LogY) * q11EdgeS002G027082P02LogP6) / ((1 : Rat) - (q11EdgeS002G027082P02LogY ^ 2))))) + ((q11EdgeS002G027082P02LogUp - q11EdgeS002G027082P02LogDown) / q11EdgeS002G027082P02LogDown)) + ((q11EdgeS002G027082P02LogK : Rat) * L2.hi))) = q11EdgeS002G027082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G027082P02LogValue : QI := ⟨((1409583742049 : Rat) / 1099511627776), ((1409583742051 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G027082P02LogValue_exact : logI q11EdgeS002G027082P02LogArgument = q11EdgeS002G027082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P02LogArgument q11EdgeS002G027082P02LogK q11EdgeS002G027082P02LogPositive q11EdgeS002G027082P02LogValue q11EdgeS002G027082P02LogK_exact q11EdgeS002G027082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02LogArgument = N3.frac (91331586571399871292394374631034046875136121) (25342624660862329788976982382332178025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt7 : (0 : Int) * 25342624660862329788976982382332178025000000 < (91331586571399871292394374631034046875136121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91331586571399871292394374631034046875136120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P02LogPositive.lo = N3.frac (1409583742049) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G027082P02LogPositive.hi = N3.frac (1409583742051) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G027082P02LogValue.lo = N3.frac (1409583742049) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G027082P02LogValue.hi = N3.frac (1409583742051) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1409583742049 : Int) * 1099511627776 = (1409583742049 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G027082P02LogPositive.lo = q11EdgeS002G027082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1409583742051 : Int) * 1099511627776 = (1409583742051 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G027082P02LogPositive.hi = q11EdgeS002G027082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P02AtanMagnitude : Rat := ((9509798354007021311989 : Rat) / 946214477550000000000)
def q11EdgeS002G027082P02AtanReduced : Rat := ((946214477550000000000 : Rat) / 9509798354007021311989)
def q11EdgeS002G027082P02AtanRatio : Rat := ((946214477550000000000 : Rat) / 9509798354007021311989)
def q11EdgeS002G027082P02AtanDown : Rat := ((6837512359 : Rat) / 68719476736)
def q11EdgeS002G027082P02AtanUp : Rat := ((109400197745 : Rat) / 1099511627776)
def q11EdgeS002G027082P02AtanIndex : Nat := 0
theorem q11EdgeS002G027082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P02AtanArgument = q11EdgeS002G027082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P02AtanArgument = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (0 : Int) * 946214477550000000000 ≤ (9509798354007021311989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9509798354007021311989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P02AtanMagnitude = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9509798354007021311989 : Int) * 946214477550000000000 = (9509798354007021311989 : Int) * 946214477550000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P02AtanArgument = q11EdgeS002G027082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P02AtanMagnitude = q11EdgeS002G027082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P02AtanMagnitude = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt5 : (1 : Int) * 946214477550000000000 < (9509798354007021311989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8563583876457021311988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (946214477550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 946214477550000000000 * (9509798354007021311989 : Int) = (946214477550000000000 : Int) * 1 * (9509798354007021311989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P02AtanMagnitude) = N3.frac (946214477550000000000) (9509798354007021311989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P02AtanReduced = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hInt14 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (946214477550000000000 : Int) * 9509798354007021311989 = (946214477550000000000 : Int) * 9509798354007021311989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P02AtanMagnitude) = q11EdgeS002G027082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P02AtanIndex_exact : atIdx q11EdgeS002G027082P02AtanReduced = q11EdgeS002G027082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P02AtanReduced = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9509798354007021311989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9509798354007021311988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (946214477550000000000 : Int) * 8 < (1 : Int) * 9509798354007021311989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1940082533607021311988 rfl
  have hBridge13 : q11EdgeS002G027082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P02AtanIndex]
theorem q11EdgeS002G027082P02AtanRatio_exact : (q11EdgeS002G027082P02AtanReduced - (q11EdgeS002G027082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P02AtanReduced * ((q11EdgeS002G027082P02AtanIndex : Rat) / 4)) = q11EdgeS002G027082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P02AtanReduced = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((946214477550000000000 : Int) * 1 - (0 : Int) * 9509798354007021311989) * (9509798354007021311989 : Int) = (946214477550000000000 : Int) * 9509798354007021311989 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P02AtanReduced - ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (946214477550000000000) (9509798354007021311989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (946214477550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9509798354007021311989 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P02AtanReduced * ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P02AtanReduced * ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (946214477550000000000 : Int) * 1 * (9509798354007021311989 : Int) = (946214477550000000000 : Int) * 9509798354007021311989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P02AtanReduced - ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P02AtanReduced * ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (946214477550000000000) (9509798354007021311989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P02AtanRatio = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hInt35 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9509798354007021311989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (946214477550000000000 : Int) * 9509798354007021311989 = (946214477550000000000 : Int) * 9509798354007021311989 := rfl
  have hBridge38 : ((q11EdgeS002G027082P02AtanReduced - ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P02AtanReduced * ((q11EdgeS002G027082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P02AtanDown_exact : rdn q11EdgeS002G027082P02AtanRatio = q11EdgeS002G027082P02AtanDown := by
  have hBridge1 : q11EdgeS002G027082P02AtanRatio = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hInt2 : 0 < (9509798354007021311989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109400197744 : Int) * 9509798354007021311989 ≤ (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2284062132781082047184 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 < ((109400197744 : Int)+1) * 9509798354007021311989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7225736221225939264804 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P02AtanRatio) = N3.frac (109400197744) 1099511627776 := root129_rdn_cert (109400197744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109400197744 : Int) * 68719476736 = (6837512359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P02AtanRatio) = q11EdgeS002G027082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P02AtanUp_exact : rup q11EdgeS002G027082P02AtanRatio = q11EdgeS002G027082P02AtanUp := by
  have hBridge1 : q11EdgeS002G027082P02AtanRatio = N3.frac (946214477550000000000) (9509798354007021311989) := rfl
  have hInt2 : 0 < (9509798354007021311989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109400197745 : Int)-1) * 9509798354007021311989 < (946214477550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2284062132781082047183 rfl
  have hInt4 : (946214477550000000000 : Int) * 1099511627776 ≤ (109400197745 : Int) * 9509798354007021311989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7225736221225939264805 rfl
  have hBridge5 : (rup q11EdgeS002G027082P02AtanRatio) = N3.frac (109400197745) 1099511627776 := root129_rup_cert (109400197745 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P02AtanUp = N3.frac (109400197745) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109400197745 : Int) * 1099511627776 = (109400197745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P02AtanRatio) = q11EdgeS002G027082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P02AtanH0 : Rat := ((8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS002G027082P02AtanH1 : Rat := ((571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS002G027082P02AtanH2 : Rat := ((72469275292228719403177135134464909644726777049295643532558471023573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS002G027082P02AtanH3 : Rat := ((2190911562825196886744931452819358843397479775 : Rat) / (693 * 2 ^ 144))
def q11EdgeS002G027082P02AtanH4 : Rat := ((51525267134230797646727 : Rat) / (99 * 2 ^ 72))
def q11EdgeS002G027082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P02AtanP1 : Rat := ((46751575259477744881 : Rat) / (1 * 2 ^ 72))
def q11EdgeS002G027082P02AtanP2 : Rat := ((2185709789242611568598575238529321704161 : Rat) / (1 * 2 ^ 144))
def q11EdgeS002G027082P02AtanP3 : Rat := ((102185375707153195022202577968246809794405862365264114149841 : Rat) / (1 * 2 ^ 216))
def q11EdgeS002G027082P02AtanP4 : Rat := ((4777327282790981481879962193830958003359157285484299043269653797131905204713921 : Rat) / (1 * 2 ^ 288))
def q11EdgeS002G027082P02AtanP5 : Rat := ((223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401 : Rat) / (1 * 2 ^ 360))
def q11EdgeS002G027082P02AtanP6 : Rat := ((10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS002G027082P02AtanH6_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 6 0 = q11EdgeS002G027082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P02AtanH5_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 5 1 = q11EdgeS002G027082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46751575259477744881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH6)) = q11EdgeS002G027082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 5 0 q11EdgeS002G027082P02AtanH6 q11EdgeS002G027082P02AtanH5 q11EdgeS002G027082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46abbe1970eb582a : q11EdgeS002G027082P02AtanH4 = N3.frac (51525267134230797646727) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanH4_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 4 2 = q11EdgeS002G027082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH4 = N3.frac (51525267134230797646727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_46abbe1970eb582a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46751575259477744881 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-46751575259477744881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH5) = N3.frac (-46751575259477744881) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-46751575259477744881 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51525267134230797646727 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH5)) = N3.frac (51525267134230797646727) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51525267134230797646727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51525267134230797646727 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH5)) = q11EdgeS002G027082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 4 1 q11EdgeS002G027082P02AtanH5 q11EdgeS002G027082P02AtanH4 q11EdgeS002G027082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_db5418e90fba5c0a : q11EdgeS002G027082P02AtanH3 = N3.frac (2190911562825196886744931452819358843397479775) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanH3_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 3 3 = q11EdgeS002G027082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH3 = N3.frac (2190911562825196886744931452819358843397479775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_db5418e90fba5c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH4 = N3.frac (51525267134230797646727) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_46abbe1970eb582a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-46751575259477744881 : Int) * (51525267134230797646727 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2408887404190686323872093738975563670654487 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH4) = N3.frac (-2408887404190686323872093738975563670654487) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2408887404190686323872093738975563670654487 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2190911562825196886744931452819358843397479775 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH4)) = N3.frac (2190911562825196886744931452819358843397479775) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2190911562825196886744931452819358843397479775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2190911562825196886744931452819358843397479775 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH4)) = q11EdgeS002G027082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 3 2 q11EdgeS002G027082P02AtanH4 q11EdgeS002G027082P02AtanH3 q11EdgeS002G027082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ac67bff17c950d9 : q11EdgeS002G027082P02AtanH2 = N3.frac (72469275292228719403177135134464909644726777049295643532558471023573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanH2_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 2 4 = q11EdgeS002G027082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH2 = N3.frac (72469275292228719403177135134464909644726777049295643532558471023573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7ac67bff17c950d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH3 = N3.frac (2190911562825196886744931452819358843397479775) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_db5418e90fba5c0a
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-46751575259477744881 : Int) * (2190911562825196886744931452819358843397479775 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-102428566816282195696011610063739990453504812656978113335807281775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH3) = N3.frac (-102428566816282195696011610063739990453504812656978113335807281775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-102428566816282195696011610063739990453504812656978113335807281775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72469275292228719403177135134464909644726777049295643532558471023573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH3)) = N3.frac (72469275292228719403177135134464909644726777049295643532558471023573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72469275292228719403177135134464909644726777049295643532558471023573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72469275292228719403177135134464909644726777049295643532558471023573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH3)) = q11EdgeS002G027082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 2 3 q11EdgeS002G027082P02AtanH3 q11EdgeS002G027082P02AtanH2 q11EdgeS002G027082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d3aebc8d846c88d6 : q11EdgeS002G027082P02AtanH1 = N3.frac (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanH1_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 1 5 = q11EdgeS002G027082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH1 = N3.frac (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d3aebc8d846c88d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH2 = N3.frac (72469275292228719403177135134464909644726777049295643532558471023573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7ac67bff17c950d9
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46751575259477744881 : Int) * (72469275292228719403177135134464909644726777049295643532558471023573 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3388052777824442018319471446723002559396814726969554977932173253229824438945105831079813 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH2) = N3.frac (-3388052777824442018319471446723002559396814726969554977932173253229824438945105831079813) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3388052777824442018319471446723002559396814726969554977932173253229824438945105831079813 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH2)) = N3.frac (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH2)) = q11EdgeS002G027082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 1 4 q11EdgeS002G027082P02AtanH2 q11EdgeS002G027082P02AtanH1 q11EdgeS002G027082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1a9580912dca29f : q11EdgeS002G027082P02AtanH0 = N3.frac (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanH0_exact : hsum (-q11EdgeS002G027082P02AtanDown ^ 2) 0 6 = q11EdgeS002G027082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge8 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (-46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P02AtanH0 = N3.frac (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b1a9580912dca29f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P02AtanH1 = N3.frac (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d3aebc8d846c88d6
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-46751575259477744881 : Int) * (571020285275479129671147025162855067756630039443967058665803720058369394610530942909599867 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-26696097841745014096341969896777911136203565785250402611886374096641239041965149370868640762294055135217530827 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH1) = N3.frac (-26696097841745014096341969896777911136203565785250402611886374096641239041965149370868640762294055135217530827) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-26696097841745014096341969896777911136203565785250402611886374096641239041965149370868640762294055135217530827 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH1)) = N3.frac (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P02AtanDown ^ 2)) * q11EdgeS002G027082P02AtanH1)) = q11EdgeS002G027082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P02AtanDown ^ 2) 0 5 q11EdgeS002G027082P02AtanH1 q11EdgeS002G027082P02AtanH0 q11EdgeS002G027082P02AtanH1_exact hBridge33
theorem q11EdgeS002G027082P02AtanP0_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe131bf991754b57 : q11EdgeS002G027082P02AtanP1 = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP1_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP1 = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fe131bf991754b57
  have hBridge2 : q11EdgeS002G027082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP0 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46751575259477744881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (46751575259477744881 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP0 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 0 q11EdgeS002G027082P02AtanP0 q11EdgeS002G027082P02AtanP1 q11EdgeS002G027082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e619b58ab47fc7b8 : q11EdgeS002G027082P02AtanP2 = N3.frac (2185709789242611568598575238529321704161) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP2_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP2 = N3.frac (2185709789242611568598575238529321704161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e619b58ab47fc7b8
  have hBridge2 : q11EdgeS002G027082P02AtanP1 = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_fe131bf991754b57
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46751575259477744881 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2185709789242611568598575238529321704161 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP1 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (2185709789242611568598575238529321704161) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2185709789242611568598575238529321704161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2185709789242611568598575238529321704161 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP1 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 1 q11EdgeS002G027082P02AtanP1 q11EdgeS002G027082P02AtanP2 q11EdgeS002G027082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3bbfa61a03558d31 : q11EdgeS002G027082P02AtanP3 = N3.frac (102185375707153195022202577968246809794405862365264114149841) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP3_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP3 = N3.frac (102185375707153195022202577968246809794405862365264114149841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3bbfa61a03558d31
  have hBridge2 : q11EdgeS002G027082P02AtanP2 = N3.frac (2185709789242611568598575238529321704161) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_e619b58ab47fc7b8
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2185709789242611568598575238529321704161 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (102185375707153195022202577968246809794405862365264114149841 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP2 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (102185375707153195022202577968246809794405862365264114149841) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102185375707153195022202577968246809794405862365264114149841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (102185375707153195022202577968246809794405862365264114149841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP2 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 2 q11EdgeS002G027082P02AtanP2 q11EdgeS002G027082P02AtanP3 q11EdgeS002G027082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d63ff55c9faeb91d : q11EdgeS002G027082P02AtanP4 = N3.frac (4777327282790981481879962193830958003359157285484299043269653797131905204713921) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP4_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP4 = N3.frac (4777327282790981481879962193830958003359157285484299043269653797131905204713921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d63ff55c9faeb91d
  have hBridge2 : q11EdgeS002G027082P02AtanP3 = N3.frac (102185375707153195022202577968246809794405862365264114149841) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_3bbfa61a03558d31
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102185375707153195022202577968246809794405862365264114149841 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4777327282790981481879962193830958003359157285484299043269653797131905204713921 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP3 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (4777327282790981481879962193830958003359157285484299043269653797131905204713921) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4777327282790981481879962193830958003359157285484299043269653797131905204713921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4777327282790981481879962193830958003359157285484299043269653797131905204713921 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP3 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 3 q11EdgeS002G027082P02AtanP3 q11EdgeS002G027082P02AtanP4 q11EdgeS002G027082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7bacb1b8d030ad36 : q11EdgeS002G027082P02AtanP5 = N3.frac (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP5_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP5 = N3.frac (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7bacb1b8d030ad36
  have hBridge2 : q11EdgeS002G027082P02AtanP4 = N3.frac (4777327282790981481879962193830958003359157285484299043269653797131905204713921) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_d63ff55c9faeb91d
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4777327282790981481879962193830958003359157285484299043269653797131905204713921 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP4 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP4 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 4 q11EdgeS002G027082P02AtanP4 q11EdgeS002G027082P02AtanP5 q11EdgeS002G027082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_90f8c58aae8b1b61 : q11EdgeS002G027082P02AtanP6 = N3.frac (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanP6_exact : (q11EdgeS002G027082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P02AtanP6 = N3.frac (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_90f8c58aae8b1b61
  have hBridge2 : q11EdgeS002G027082P02AtanP5 = N3.frac (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_7bacb1b8d030ad36
  have hBridge3 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6837512359 : Int) * (6837512359 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (46751575259477744881 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P02AtanDown ^ 2) = (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanDown) := pow_two q11EdgeS002G027082P02AtanDown
  have hBridge10 : (q11EdgeS002G027082P02AtanDown ^ 2) = N3.frac (46751575259477744881) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223347576000558889970801428104896724812690286604568173181896896401282659132458659389809871827188401 : Int) * (46751575259477744881 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P02AtanP5 * (q11EdgeS002G027082P02AtanDown ^ 2)) = N3.frac (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P02AtanP5 * (q11EdgeS002G027082P02AtanDown ^ 2)) = q11EdgeS002G027082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P02AtanDown ^ 2) 5 q11EdgeS002G027082P02AtanP5 q11EdgeS002G027082P02AtanP6 q11EdgeS002G027082P02AtanP5_exact hBridge19
def q11EdgeS002G027082P02AtanSeries : QI := ⟨((3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Rat) / (45045 * 2 ^ 468)), ((3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G027082P02AtanShifted : QI := ⟨((3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Rat) / (45045 * 2 ^ 468)), ((3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS002G027082P02AtanPositive : QI := ⟨((963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Rat) / (859165191650390625 * 2 ^ 468)), ((963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS002G027082P02AtanValue : QI := ⟨((809033760397 : Rat) / 549755813888), ((404516880199 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d1bc5498068578c2 : q11EdgeS002G027082P02AtanSeries.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_010f14e4b1716aae : q11EdgeS002G027082P02AtanSeries.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanSeries_exact : atser q11EdgeS002G027082P02AtanRatio = q11EdgeS002G027082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P02AtanRatio q11EdgeS002G027082P02AtanDown q11EdgeS002G027082P02AtanUp q11EdgeS002G027082P02AtanH0 q11EdgeS002G027082P02AtanP6 q11EdgeS002G027082P02AtanSeries
    q11EdgeS002G027082P02AtanDown_exact q11EdgeS002G027082P02AtanUp_exact q11EdgeS002G027082P02AtanH0_exact q11EdgeS002G027082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02AtanDown = N3.frac (6837512359) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G027082P02AtanUp = N3.frac (109400197745) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P02AtanH0 = N3.frac (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_b1a9580912dca29f
  have hBridge7 : q11EdgeS002G027082P02AtanP6 = N3.frac (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_90f8c58aae8b1b61
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6837512359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6837512359 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6837512359 : Int) * (8111003951469587120540708297978274888720536466182077949388876842262463032980153107230848388640929500870437161013 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (55459089762071138149324315750040309265126017784630143523247821906098484509782421472403178123387590675449315346159260459667 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) = N3.frac (55459089762071138149324315750040309265126017784630143523247821906098484509782421472403178123387590675449315346159260459667) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6837512359 : Int) * (10441851008412054331649448741413349598247706553764676989973353564436265226688284776403543265897546621552076234200325281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) = N3.frac (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat)) = N3.frac (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55459089762071138149324315750040309265126017784630143523247821906098484509782421472403178123387590675449315346159260459667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) - ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat))) = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55459089762071138149324315750040309265126017784630143523247821906098484509782421472403178123387590675449315346159260459667 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (71396285320854034457232590624950773005606378304771276896585724077509666355283083799170778651965698252641017013454902590657647879 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3404675906617477173753911344130369989889488689557314903071174067501463551385276144449590424977281177729416089320618807221621528675752237001890751 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) + ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat))) = N3.frac (3404675906617477173753911344130369989889488689557314903071174067501463551385276144449590424977281177729416089320618807221621528675752237001890751) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((109400197745 : Int) * 68719476736 - (6837512359 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS002G027082P02AtanUp - q11EdgeS002G027082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3404675906617477173753911344130369989889488689557314903071174067501463551385276144449590424977281177729416089320618807221621528675752237001890751 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) + ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P02AtanUp - q11EdgeS002G027082P02AtanDown)) = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P02AtanSeries.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1bc5498068578c2
  have hBridge52 : q11EdgeS002G027082P02AtanSeries.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_010f14e4b1716aae
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) - ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat))) = q11EdgeS002G027082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanH0) + ((q11EdgeS002G027082P02AtanDown * q11EdgeS002G027082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P02AtanUp - q11EdgeS002G027082P02AtanDown)) = q11EdgeS002G027082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ebbd64dcda139f0e : q11EdgeS002G027082P02AtanShifted.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712bdf95ab5d1a51 : q11EdgeS002G027082P02AtanShifted.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanShifted_exact : atanS q11EdgeS002G027082P02AtanReduced = q11EdgeS002G027082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P02AtanReduced q11EdgeS002G027082P02AtanRatio q11EdgeS002G027082P02AtanIndex q11EdgeS002G027082P02AtanSeries q11EdgeS002G027082P02AtanShifted
    q11EdgeS002G027082P02AtanIndex_exact q11EdgeS002G027082P02AtanRatio_exact q11EdgeS002G027082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02AtanSeries.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d1bc5498068578c2
  have hBridge5 : q11EdgeS002G027082P02AtanSeries.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_010f14e4b1716aae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P02AtanSeries.lo) = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P02AtanSeries.hi) = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P02AtanShifted.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebbd64dcda139f0e
  have hBridge17 : q11EdgeS002G027082P02AtanShifted.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_712bdf95ab5d1a51
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P02AtanSeries.lo) = q11EdgeS002G027082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P02AtanSeries.hi) = q11EdgeS002G027082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_852c81171f5c13a6 : q11EdgeS002G027082P02AtanPositive.lo = N3.frac (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37aa5824a7316470 : q11EdgeS002G027082P02AtanPositive.hi = N3.frac (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P02AtanPositive_exact : atanP q11EdgeS002G027082P02AtanMagnitude = q11EdgeS002G027082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P02AtanMagnitude q11EdgeS002G027082P02AtanReduced q11EdgeS002G027082P02AtanShifted q11EdgeS002G027082P02AtanPositive
    q11EdgeS002G027082P02AtanReduced_exact q11EdgeS002G027082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02AtanMagnitude = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (1 : Int) * 946214477550000000000 < (9509798354007021311989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8563583876457021311988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P02AtanShifted.lo = N3.frac (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ebbd64dcda139f0e
  have hBridge24 : q11EdgeS002G027082P02AtanShifted.hi = N3.frac (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_712bdf95ab5d1a51
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3404675906648700900346829370467797406620669990912638480086249981908602114562472548652116526524740089510156331144468053996060634649011272236686271 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P02AtanShifted.hi) = N3.frac (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3404675906616982397496637825671581368036457780700386050869522002552570212317419002461748313206552924233357967031728004973718286200798979502089281 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P02AtanShifted.lo) = N3.frac (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P02AtanPositive.lo = N3.frac (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_852c81171f5c13a6
  have hBridge46 : q11EdgeS002G027082P02AtanPositive.hi = N3.frac (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37aa5824a7316470
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P02AtanShifted.hi) = q11EdgeS002G027082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P02AtanShifted.lo) = q11EdgeS002G027082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P02AtanValue_exact : atanI q11EdgeS002G027082P02AtanArgument = q11EdgeS002G027082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P02AtanArgument q11EdgeS002G027082P02AtanMagnitude q11EdgeS002G027082P02AtanPositive q11EdgeS002G027082P02AtanValue
    q11EdgeS002G027082P02AtanMagnitude_exact q11EdgeS002G027082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02AtanArgument = N3.frac (9509798354007021311989) (946214477550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (946214477550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946214477549999999999 rfl
  have hInt7 : (0 : Int) * 946214477550000000000 ≤ (9509798354007021311989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9509798354007021311989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P02AtanPositive.lo = N3.frac (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_852c81171f5c13a6
  have hBridge10 : q11EdgeS002G027082P02AtanPositive.hi = N3.frac (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_37aa5824a7316470
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1618067520794 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 456126212264814446578385324477672537994521725842327979021436653837259913134064225604993405362544038695231436178693654127478042642612981363787819506099596296192 rfl
  have hInt13 : (963632543147550757342464584965580194294365308896836391178536339974894414866944954226501752156481820568248038573714062242070220136488658995506628343847649211517 : Int) * 1099511627776 < ((1618067520794 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 198682794453097801117500494048630747004673776000876861486157866604578021527295963519572112225485557518459519536391545572843279964605962226612180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P02AtanPositive.lo) = N3.frac (1618067520794) 1099511627776 := root129_rdn_cert (1618067520794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1618067520796 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 466502426039601768701227157043098912436231600172925737548849104521145889780851500810546752493168094799022566863538207032322071369981129548710464283618725330943 rfl
  have hInt17 : (963632543148155739776200352273877855634014557062424992816558897900904870798705292135381478125072647951187729490830923194298463970854266969079130914830521273219 : Int) * 1099511627776 ≤ (1618067520796 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188306580678310478994658661483204372562963901670279102958745415920692044880508688314018765094861501414668388851546992667999251237237814041689535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS002G027082P02AtanPositive.hi) = N3.frac (1618067520796) 1099511627776 := root129_rup_cert (1618067520796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P02AtanValue.lo = N3.frac (809033760397) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G027082P02AtanValue.hi = N3.frac (404516880199) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1618067520794 : Int) * 549755813888 = (809033760397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P02AtanPositive.lo) = q11EdgeS002G027082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1618067520796 : Int) * 274877906944 = (404516880199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P02AtanPositive.hi) = q11EdgeS002G027082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P02 : EV := ⟨⟨((-55189758991 : Rat) / 137438953472), ((-441518071925 : Rat) / 1099511627776)⟩, ⟨((1409583742049 : Rat) / 2199023255552), ((1409583742051 : Rat) / 2199023255552)⟩, ⟨((809033760397 : Rat) / 549755813888), ((404516880199 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G027082P02AtU_exact : edge q11EdgeS002G027082P02U q11EdgeS002G027082Y = q11EdgeS002G027082P02 := by
  refine q11Edge082_exact q11EdgeS002G027082P02U q11EdgeS002G027082Y q11EdgeS002G027082P02LogArgument q11EdgeS002G027082P02AtanArgument q11EdgeS002G027082P02LogValue q11EdgeS002G027082P02AtanValue q11EdgeS002G027082P02
    q11EdgeS002G027082P02LogArgument_exact q11EdgeS002G027082P02AtanArgument_exact q11EdgeS002G027082P02LogValue_exact q11EdgeS002G027082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P02U = N3.frac (9509798354007021311989) (5034145872028573805000) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (5034145872028573805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5034145872028573804999 rfl
  have hInt18 : (0 : Int) * 5034145872028573805000 ≤ (9509798354007021311989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9509798354007021311989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P02LogValue.lo = N3.frac (1409583742049) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G027082P02LogValue.hi = N3.frac (1409583742051) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1409583742049 : Int) * (2199023255552 : Int) = (1409583742049 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) = N3.frac (1409583742049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1409583742051 : Int) * (2199023255552 : Int) = (1409583742051 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) = N3.frac (1409583742051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P02AtanValue.lo = N3.frac (809033760397) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G027082P02AtanValue.hi = N3.frac (404516880199) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1409583742049 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789439513503 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) - (1 : Rat)) = N3.frac (-789439513503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9509798354007021311989 : Int) * (-789439513503 : Int) * (11070203844431936343038608015360000 : Int) = (-7507410586098933075182748941287467 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7507410586098933075182748941287467) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (809033760397 : Int) * (4324298376731225133999456256 : Int) = (1196124151428686305605234375 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.lo) = N3.frac (1196124151428686305605234375) (4324298376731225133999456256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4324298376731225133999456256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7507410586098933075182748941287467 : Int) * 4324298376731225133999456256 + (1196124151428686305605234375 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (-4445332758441496132833348941287467 : Int) * 11070203844431936343038608015360000 * 4324298376731225133999456256 := rfl
  have hBridge57 : ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.lo)) = N3.frac (-4445332758441496132833348941287467) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1409583742051 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-789439513501 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) - (1 : Rat)) = N3.frac (-789439513501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9509798354007021311989 : Int) * (-789439513501 : Int) * (11070203844431936343038608015360000 : Int) = (-7507410586079913478474734898663489 : Int) * 5034145872028573805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7507410586079913478474734898663489) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (404516880199 : Int) * (2162149188365612566999728128 : Int) = (598062075715082382863203125 : Int) * 1006829174405714761 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.hi) = N3.frac (598062075715082382863203125) (2162149188365612566999728128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2162149188365612566999728128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11070203844431936343038608015360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7507410586079913478474734898663489 : Int) * 2162149188365612566999728128 + (598062075715082382863203125 : Int) * 11070203844431936343038608015360000) * (11070203844431936343038608015360000 : Int) = (-4445332758418691678215134898663489 : Int) * 11070203844431936343038608015360000 * 2162149188365612566999728128 := rfl
  have hBridge77 : ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.hi)) = N3.frac (-4445332758418691678215134898663489) (11070203844431936343038608015360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-441518071928 : Int) * 11070203844431936343038608015360000 ≤ (-4445332758441496132833348941287467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3536174729632802434324714496196608 rfl
  have hInt80 : (-4445332758441496132833348941287467 : Int) * 1099511627776 < ((-441518071928 : Int)+1) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7534029114799133908713893519163391 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.lo))) = N3.frac (-441518071928) 1099511627776 := root129_rdn_cert (-441518071928 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11070203844431936343038608015360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-441518071925 : Int)-1) * 11070203844431936343038608015360000 < (-4445332758418691678215134898663489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6469530058585372371718995533889535 rfl
  have hInt84 : (-4445332758418691678215134898663489 : Int) * 1099511627776 ≤ (-441518071925 : Int) * 11070203844431936343038608015360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4600673785846563971319612481470464 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.hi))) = N3.frac (-441518071925) 1099511627776 := root129_rup_cert (-441518071925 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P02.g.lo = N3.frac (-55189758991) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-441518071928 : Int) * 137438953472 = (-55189758991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.lo))) = q11EdgeS002G027082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P02.g.hi = N3.frac (-441518071925) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-441518071925 : Int) * 1099511627776 = (-441518071925 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P02AtanValue.hi))) = q11EdgeS002G027082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P02.l.lo = N3.frac (1409583742049) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1409583742049 : Int) * 2199023255552 = (1409583742049 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.lo) = q11EdgeS002G027082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P02.l.hi = N3.frac (1409583742051) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1409583742051 : Int) * 2199023255552 = (1409583742051 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P02LogValue.hi) = q11EdgeS002G027082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P02.a.lo = N3.frac (809033760397) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (809033760397 : Int) * 549755813888 = (809033760397 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G027082P02AtanValue.lo = q11EdgeS002G027082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P02.a.hi = N3.frac (404516880199) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404516880199 : Int) * 274877906944 = (404516880199 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G027082P02AtanValue.hi = q11EdgeS002G027082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P02_exact : edge (q11EdgeS002G027082X - pinnedEdge 2) q11EdgeS002G027082Y = q11EdgeS002G027082P02 := by
  rw [q11EdgeS002G027082P02U_exact]
  exact q11EdgeS002G027082P02AtU_exact

end Li2Lean.P0.Q11Data
end
