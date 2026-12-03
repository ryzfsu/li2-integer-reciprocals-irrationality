/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082F01U : Rat := ((19576383632104252154501 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082F01LogArgument : Rat := ((384096969044783150575481591566982100374559001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082F01AtanArgument : Rat := ((19576383632104252154501 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082F01U_exact : q11EdgeS002G025082X + frequencyEdge 1 = q11EdgeS002G025082F01U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 2 + (3 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (19576383632104252154501 : Int) * 5032881635875131245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G025082X + frequencyEdge 1) = N3.frac (19576383632104252154501) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082F01U = N3.frac (19576383632104252154501) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19576383632104252154501 : Int) * 5032881635875131245000 = (19576383632104252154501 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X + frequencyEdge 1) = q11EdgeS002G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082F01LogArgument_exact : q11EdgeS002G025082F01U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082F01LogArgument := by
  have hBridge1 : q11EdgeS002G025082F01U = N3.frac (19576383632104252154501) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19576383632104252154501 : Int) * (19576383632104252154501 : Int) * (25329897560729137168116225845975250025000000 : Int) = (383234796111319271765959091566982100374559001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082F01U * q11EdgeS002G025082F01U) = N3.frac (383234796111319271765959091566982100374559001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01U ^ 2) = (q11EdgeS002G025082F01U * q11EdgeS002G025082F01U) := pow_two q11EdgeS002G025082F01U
  have hBridge8 : (q11EdgeS002G025082F01U ^ 2) = N3.frac (383234796111319271765959091566982100374559001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((383234796111319271765959091566982100374559001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082F01U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082F01LogArgument = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 = (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082F01U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082F01AtanArgument_exact : q11EdgeS002G025082F01U / q11EdgeS002G025082Y = q11EdgeS002G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G025082F01U = N3.frac (19576383632104252154501) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19576383632104252154501 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (19576383632104252154501 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082F01U / q11EdgeS002G025082Y) = N3.frac (19576383632104252154501) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082F01AtanArgument = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19576383632104252154501 : Int) * 928532677650000000000 = (19576383632104252154501 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082F01U / q11EdgeS002G025082Y) = q11EdgeS002G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082F01LogK : Int := 4
def q11EdgeS002G025082F01LogDown : Rat := ((521023479573 : Rat) / 549755813888)
def q11EdgeS002G025082F01LogUp : Rat := ((1042046959147 : Rat) / 1099511627776)
def q11EdgeS002G025082F01LogY : Rat := ((-28732334315 : Rat) / 1070779293461)
theorem q11EdgeS002G025082F01LogK_exact : logRed q11EdgeS002G025082F01LogArgument = q11EdgeS002G025082F01LogK := by
  have hBridge1 : q11EdgeS002G025082F01LogArgument = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7128018233684049309714251253511909706441001 : Int) * 384096969044783150575481591566982100374559001 + (-108087693299584801114804147364570746659313784 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082F01LogArgument.num = (384096969044783150575481591566982100374559001 : Int) ∧ q11EdgeS002G025082F01LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (7128018233684049309714251253511909706441001) (-108087693299584801114804147364570746659313784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 384096969044783150575481591566982100374559001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (384096969044783150575481591566982100374559001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 384096969044783150575481591566982100374559001 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (405278360971666194689859613535604000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384096969044783150575481591566982100374559001 : Int) * 1 * (405278360971666194689859613535604000400000000 : Int) = (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082F01LogArgument / pow2z (4 : Int)) = N3.frac (384096969044783150575481591566982100374559001) (405278360971666194689859613535604000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (405278360971666194689859613535604000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405278360971666194689859613535604000399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (384096969044783150575481591566982100374559001 : Int) * 3 ≤ (4 : Int) * 405278360971666194689859613535604000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468822536752315327032993679441469700476322997 rfl
  have hBridge42 : (q11EdgeS002G025082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (405278360971666194689859613535604000400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405278360971666194689859613535604000399999999 rfl
  have hInt45 : (2 : Int) * 405278360971666194689859613535604000400000000 ≤ (384096969044783150575481591566982100374559001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341734185191017062346725547629738300323677003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 384096969044783150575481591566982100374559001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G025082F01LogDown_exact : rdn (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK) = q11EdgeS002G025082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogArgument = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405278360971666194689859613535604000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384096969044783150575481591566982100374559001 : Int) * 1 * (405278360971666194689859613535604000400000000 : Int) = (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK) = N3.frac (384096969044783150575481591566982100374559001) (405278360971666194689859613535604000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405278360971666194689859613535604000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1042046959146 : Int) * 405278360971666194689859613535604000400000000 ≤ (384096969044783150575481591566982100374559001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57721688652053052524793297433818829262411776 rfl
  have hInt18 : (384096969044783150575481591566982100374559001 : Int) * 1099511627776 < ((1042046959146 : Int)+1) * 405278360971666194689859613535604000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347556672319613142165066316101785171137588223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK)) = N3.frac (1042046959146) 1099511627776 := root129_rdn_cert (1042046959146 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F01LogDown = N3.frac (521023479573) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042046959146 : Int) * 549755813888 = (521023479573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK)) = q11EdgeS002G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F01LogUp_exact : rup (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK) = q11EdgeS002G025082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogArgument = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (405278360971666194689859613535604000400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384096969044783150575481591566982100374559001 : Int) * 1 * (405278360971666194689859613535604000400000000 : Int) = (384096969044783150575481591566982100374559001 : Int) * 25329897560729137168116225845975250025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK) = N3.frac (384096969044783150575481591566982100374559001) (405278360971666194689859613535604000400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (405278360971666194689859613535604000400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1042046959147 : Int)-1) * 405278360971666194689859613535604000400000000 < (384096969044783150575481591566982100374559001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57721688652053052524793297433818829262411775 rfl
  have hInt18 : (384096969044783150575481591566982100374559001 : Int) * 1099511627776 ≤ (1042046959147 : Int) * 405278360971666194689859613535604000400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347556672319613142165066316101785171137588224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK)) = N3.frac (1042046959147) 1099511627776 := root129_rup_cert (1042046959147 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082F01LogUp = N3.frac (1042046959147) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1042046959147 : Int) * 1099511627776 = (1042046959147 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082F01LogArgument / pow2z q11EdgeS002G025082F01LogK)) = q11EdgeS002G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082F01LogY_exact : logCoordinate q11EdgeS002G025082F01LogDown = q11EdgeS002G025082F01LogY := by
  have hBridge1 : q11EdgeS002G025082F01LogDown = N3.frac (521023479573) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((521023479573 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-28732334315 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082F01LogDown - (1 : Rat)) = N3.frac (-28732334315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((521023479573 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1070779293461 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082F01LogDown + (1 : Rat)) = N3.frac (1070779293461) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28732334315 : Int) * 549755813888 * (1070779293461 : Int) = (-28732334315 : Int) * 549755813888 * (1070779293461 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082F01LogDown - (1 : Rat)) / (q11EdgeS002G025082F01LogDown + (1 : Rat))) = N3.frac (-28732334315) (1070779293461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082F01LogDown = ((q11EdgeS002G025082F01LogDown - (1 : Rat)) / (q11EdgeS002G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082F01LogDown = N3.frac (-28732334315) (1070779293461) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt23 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28732334315 : Int) * 1070779293461 = (-28732334315 : Int) * 1070779293461 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082F01LogDown = q11EdgeS002G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082F01LogH0 : Rat := ((1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468 : Rat) / 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493)
def q11EdgeS002G025082F01LogH1 : Rat := ((399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671 : Rat) / 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333)
def q11EdgeS002G025082F01LogH2 : Rat := ((1045096622698636013066312049411490030794551380347209736248559144709902833248 : Rat) / 5222795541122273540056290454991907516065519739582487380244413551236269746865)
def q11EdgeS002G025082F01LogH3 : Rat := ((130220193706660169981698409233722708336345312375359 : Rat) / 911030867068182410356361947507798928535812196056613)
def q11EdgeS002G025082F01LogH4 : Rat := ((12619681171669922269616756 : Rat) / 113510261235178997378493579)
def q11EdgeS002G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F01LogP1 : Rat := ((825547035188926519225 : Rat) / 1146568295304838357358521)
def q11EdgeS002G025082F01LogP2 : Rat := ((681527907309226680593831725416474294600625 : Rat) / 1314618855798243016387246677500431354308531307441)
def q11EdgeS002G025082F01LogP3 : Rat := ((562633343277645609589760452697597977949572929847458292759515625 : Rat) / 1507300300468188611848857274167938677075186072029577887516425267312054761)
def q11EdgeS002G025082F01LogP4 : Rat := ((464480288441293873922964445857656484847982759244243312085145497719338182028250390625 : Rat) / 1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481)
def q11EdgeS002G025082F01LogP5 : Rat := ((383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625 : Rat) / 1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601)
def q11EdgeS002G025082F01LogP6 : Rat := ((316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625 : Rat) / 2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121)
theorem q11EdgeS002G025082F01LogH6_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 6 0 = q11EdgeS002G025082F01LogH6 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082F01LogH5_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 5 1 = q11EdgeS002G025082F01LogH5 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1146568295304838357358521 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH6)) = q11EdgeS002G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 5 0 q11EdgeS002G025082F01LogH6 q11EdgeS002G025082F01LogH5 q11EdgeS002G025082F01LogH6_exact hBridge32
theorem q11EdgeS002G025082F01LogH4_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 4 2 = q11EdgeS002G025082F01LogH4 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH4 = N3.frac (12619681171669922269616756) (113510261235178997378493579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12612251248353221930943731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (1 : Int) * (12612251248353221930943731 : Int) = (825547035188926519225 : Int) * 1146568295304838357358521 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH5) = N3.frac (825547035188926519225) (12612251248353221930943731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12612251248353221930943731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113510261235178997378493579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12612251248353221930943731 + (825547035188926519225 : Int) * 9) * (113510261235178997378493579 : Int) = (12619681171669922269616756 : Int) * 9 * 12612251248353221930943731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH5)) = N3.frac (12619681171669922269616756) (113510261235178997378493579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113510261235178997378493579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113510261235178997378493579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12619681171669922269616756 : Int) * 113510261235178997378493579 = (12619681171669922269616756 : Int) * 113510261235178997378493579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH5)) = q11EdgeS002G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 4 1 q11EdgeS002G025082F01LogH5 q11EdgeS002G025082F01LogH4 q11EdgeS002G025082F01LogH5_exact hBridge32
theorem q11EdgeS002G025082F01LogH3_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 3 3 = q11EdgeS002G025082F01LogH3 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH3 = N3.frac (130220193706660169981698409233722708336345312375359) (911030867068182410356361947507798928535812196056613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH4 = N3.frac (12619681171669922269616756) (113510261235178997378493579) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113510261235178997378493579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130147266724026058622337421072542704076544599436659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (12619681171669922269616756 : Int) * (130147266724026058622337421072542704076544599436659 : Int) = (10418140376301622765855451597143465685816134100 : Int) * 1146568295304838357358521 * 113510261235178997378493579 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH4) = N3.frac (10418140376301622765855451597143465685816134100) (130147266724026058622337421072542704076544599436659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130147266724026058622337421072542704076544599436659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (911030867068182410356361947507798928535812196056613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130147266724026058622337421072542704076544599436659 + (10418140376301622765855451597143465685816134100 : Int) * 7) * (911030867068182410356361947507798928535812196056613 : Int) = (130220193706660169981698409233722708336345312375359 : Int) * 7 * 130147266724026058622337421072542704076544599436659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH4)) = N3.frac (130220193706660169981698409233722708336345312375359) (911030867068182410356361947507798928535812196056613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (911030867068182410356361947507798928535812196056613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (911030867068182410356361947507798928535812196056613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130220193706660169981698409233722708336345312375359 : Int) * 911030867068182410356361947507798928535812196056613 = (130220193706660169981698409233722708336345312375359 : Int) * 911030867068182410356361947507798928535812196056613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH4)) = q11EdgeS002G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 3 2 q11EdgeS002G025082F01LogH4 q11EdgeS002G025082F01LogH3 q11EdgeS002G025082F01LogH4_exact hBridge32
theorem q11EdgeS002G025082F01LogH2_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 2 4 = q11EdgeS002G025082F01LogH2 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH2 = N3.frac (1045096622698636013066312049411490030794551380347209736248559144709902833248) (5222795541122273540056290454991907516065519739582487380244413551236269746865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH3 = N3.frac (130220193706660169981698409233722708336345312375359) (911030867068182410356361947507798928535812196056613) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (911030867068182410356361947507798928535812196056613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1044559108224454708011258090998381503213103947916497476048882710247253949373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (130220193706660169981698409233722708336345312375359 : Int) * (1044559108224454708011258090998381503213103947916497476048882710247253949373 : Int) = (107502894836261011010791682621705516289486486142452039935286892529776775 : Int) * 1146568295304838357358521 * 911030867068182410356361947507798928535812196056613 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH3) = N3.frac (107502894836261011010791682621705516289486486142452039935286892529776775) (1044559108224454708011258090998381503213103947916497476048882710247253949373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1044559108224454708011258090998381503213103947916497476048882710247253949373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5222795541122273540056290454991907516065519739582487380244413551236269746865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1044559108224454708011258090998381503213103947916497476048882710247253949373 + (107502894836261011010791682621705516289486486142452039935286892529776775 : Int) * 5) * (5222795541122273540056290454991907516065519739582487380244413551236269746865 : Int) = (1045096622698636013066312049411490030794551380347209736248559144709902833248 : Int) * 5 * 1044559108224454708011258090998381503213103947916497476048882710247253949373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH3)) = N3.frac (1045096622698636013066312049411490030794551380347209736248559144709902833248) (5222795541122273540056290454991907516065519739582487380244413551236269746865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5222795541122273540056290454991907516065519739582487380244413551236269746865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5222795541122273540056290454991907516065519739582487380244413551236269746865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1045096622698636013066312049411490030794551380347209736248559144709902833248 : Int) * 5222795541122273540056290454991907516065519739582487380244413551236269746865 = (1045096622698636013066312049411490030794551380347209736248559144709902833248 : Int) * 5222795541122273540056290454991907516065519739582487380244413551236269746865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH3)) = q11EdgeS002G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 2 3 q11EdgeS002G025082F01LogH3 q11EdgeS002G025082F01LogH2 q11EdgeS002G025082F01LogH3_exact hBridge32
theorem q11EdgeS002G025082F01LogH1_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 1 5 = q11EdgeS002G025082F01LogH1 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH1 = N3.frac (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671) (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH2 = N3.frac (1045096622698636013066312049411490030794551380347209736248559144709902833248) (5222795541122273540056290454991907516065519739582487380244413551236269746865) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5222795541122273540056290454991907516065519739582487380244413551236269746865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (1045096622698636013066312049411490030794551380347209736248559144709902833248 : Int) * (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) = (172555283670963825262274319776055808891497921487919784333509486469573361551514166870702048238560 : Int) * 1146568295304838357358521 * 5222795541122273540056290454991907516065519739582487380244413551236269746865 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH2) = N3.frac (172555283670963825262274319776055808891497921487919784333509486469573361551514166870702048238560) (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 + (172555283670963825262274319776055808891497921487919784333509486469573361551514166870702048238560 : Int) * 3) * (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) = (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671 : Int) * 3 * 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH2)) = N3.frac (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671) (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671 : Int) * 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 = (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671 : Int) * 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH2)) = q11EdgeS002G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 1 4 q11EdgeS002G025082F01LogH2 q11EdgeS002G025082F01LogH1 q11EdgeS002G025082F01LogH2_exact hBridge32
theorem q11EdgeS002G025082F01LogH0_exact : hsum (q11EdgeS002G025082F01LogY ^ 2) 0 6 = q11EdgeS002G025082F01LogH0 := by
  have hBridge1 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt2 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge6 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge8 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082F01LogH0 = N3.frac (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468) (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082F01LogH1 = N3.frac (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671) (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333) := rfl
  have hInt19 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (825547035188926519225 : Int) * (399392007304356028686667396537034558553022492708784878701571739502313519312424302461598113162957671 : Int) * (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) = (329716887508265203812950972922234466899016367095003467215520868098329087789587648597471662443642507875260732988042724975 : Int) * 1146568295304838357358521 * 1197658356062055194584215366651775508232392984361890876751714690047531837852618364884182233344157333 := rfl
  have hBridge23 : ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH1) = N3.frac (329716887508265203812950972922234466899016367095003467215520868098329087789587648597471662443642507875260732988042724975) (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 + (329716887508265203812950972922234466899016367095003467215520868098329087789587648597471662443642507875260732988042724975 : Int) * 1) * (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) = (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468 : Int) * 1 * 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH1)) = N3.frac (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468) (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468 : Int) * 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 = (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468 : Int) * 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082F01LogY ^ 2) * q11EdgeS002G025082F01LogH1)) = q11EdgeS002G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 0 5 q11EdgeS002G025082F01LogH1 q11EdgeS002G025082F01LogH0 q11EdgeS002G025082F01LogH1_exact hBridge32
theorem q11EdgeS002G025082F01LogP0_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F01LogP0 := by
  have hBridge1 : q11EdgeS002G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082F01LogP1_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F01LogP1 := by
  have hBridge1 : q11EdgeS002G025082F01LogP1 = N3.frac (825547035188926519225) (1146568295304838357358521) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (825547035188926519225 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP0 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825547035188926519225 : Int) * 1146568295304838357358521 = (825547035188926519225 : Int) * 1146568295304838357358521 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP0 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 0 q11EdgeS002G025082F01LogP0 q11EdgeS002G025082F01LogP1 q11EdgeS002G025082F01LogP0_exact hBridge19
theorem q11EdgeS002G025082F01LogP2_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F01LogP2 := by
  have hBridge1 : q11EdgeS002G025082F01LogP2 = N3.frac (681527907309226680593831725416474294600625) (1314618855798243016387246677500431354308531307441) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP1 = N3.frac (825547035188926519225) (1146568295304838357358521) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1314618855798243016387246677500431354308531307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825547035188926519225 : Int) * (825547035188926519225 : Int) * (1314618855798243016387246677500431354308531307441 : Int) = (681527907309226680593831725416474294600625 : Int) * 1146568295304838357358521 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP1 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (681527907309226680593831725416474294600625) (1314618855798243016387246677500431354308531307441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1314618855798243016387246677500431354308531307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1314618855798243016387246677500431354308531307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681527907309226680593831725416474294600625 : Int) * 1314618855798243016387246677500431354308531307441 = (681527907309226680593831725416474294600625 : Int) * 1314618855798243016387246677500431354308531307441 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP1 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 1 q11EdgeS002G025082F01LogP1 q11EdgeS002G025082F01LogP2 q11EdgeS002G025082F01LogP1_exact hBridge19
theorem q11EdgeS002G025082F01LogP3_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F01LogP3 := by
  have hBridge1 : q11EdgeS002G025082F01LogP3 = N3.frac (562633343277645609589760452697597977949572929847458292759515625) (1507300300468188611848857274167938677075186072029577887516425267312054761) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP2 = N3.frac (681527907309226680593831725416474294600625) (1314618855798243016387246677500431354308531307441) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1314618855798243016387246677500431354308531307441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1507300300468188611848857274167938677075186072029577887516425267312054761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681527907309226680593831725416474294600625 : Int) * (825547035188926519225 : Int) * (1507300300468188611848857274167938677075186072029577887516425267312054761 : Int) = (562633343277645609589760452697597977949572929847458292759515625 : Int) * 1314618855798243016387246677500431354308531307441 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP2 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (562633343277645609589760452697597977949572929847458292759515625) (1507300300468188611848857274167938677075186072029577887516425267312054761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1507300300468188611848857274167938677075186072029577887516425267312054761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1507300300468188611848857274167938677075186072029577887516425267312054761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562633343277645609589760452697597977949572929847458292759515625 : Int) * 1507300300468188611848857274167938677075186072029577887516425267312054761 = (562633343277645609589760452697597977949572929847458292759515625 : Int) * 1507300300468188611848857274167938677075186072029577887516425267312054761 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP2 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 2 q11EdgeS002G025082F01LogP2 q11EdgeS002G025082F01LogP3 q11EdgeS002G025082F01LogP2_exact hBridge19
theorem q11EdgeS002G025082F01LogP4_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F01LogP4 := by
  have hBridge1 : q11EdgeS002G025082F01LogP4 = N3.frac (464480288441293873922964445857656484847982759244243312085145497719338182028250390625) (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP3 = N3.frac (562633343277645609589760452697597977949572929847458292759515625) (1507300300468188611848857274167938677075186072029577887516425267312054761) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1507300300468188611848857274167938677075186072029577887516425267312054761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (562633343277645609589760452697597977949572929847458292759515625 : Int) * (825547035188926519225 : Int) * (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 : Int) = (464480288441293873922964445857656484847982759244243312085145497719338182028250390625 : Int) * 1507300300468188611848857274167938677075186072029577887516425267312054761 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP3 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (464480288441293873922964445857656484847982759244243312085145497719338182028250390625) (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (464480288441293873922964445857656484847982759244243312085145497719338182028250390625 : Int) * 1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 = (464480288441293873922964445857656484847982759244243312085145497719338182028250390625 : Int) * 1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP3 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 3 q11EdgeS002G025082F01LogP3 q11EdgeS002G025082F01LogP4 q11EdgeS002G025082F01LogP3_exact hBridge19
theorem q11EdgeS002G025082F01LogP5_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F01LogP5 := by
  have hBridge1 : q11EdgeS002G025082F01LogP5 = N3.frac (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625) (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP4 = N3.frac (464480288441293873922964445857656484847982759244243312085145497719338182028250390625) (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (464480288441293873922964445857656484847982759244243312085145497719338182028250390625 : Int) * (825547035188926519225 : Int) * (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 : Int) = (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625 : Int) * 1728222736020281666066688840767352825732168808603017138169862467601056043077371377899252861968481 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP4 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625) (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625 : Int) * 1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 = (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625 : Int) * 1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP4 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 4 q11EdgeS002G025082F01LogP4 q11EdgeS002G025082F01LogP5 q11EdgeS002G025082F01LogP4_exact hBridge19
theorem q11EdgeS002G025082F01LogP6_exact : (q11EdgeS002G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F01LogP6 := by
  have hBridge1 : q11EdgeS002G025082F01LogP6 = N3.frac (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625) (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121) := rfl
  have hBridge2 : q11EdgeS002G025082F01LogP5 = N3.frac (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625) (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601) := rfl
  have hBridge3 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hInt4 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge8 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge10 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge9.trans hBridge8
  have hInt11 : (1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383450325026407573324604769043788011664092602123282243077297613757030814047507134919297343792527822265625 : Int) * (825547035188926519225 : Int) * (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 : Int) = (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625 : Int) * 1981525396345838015279914305755869702912814722048396456062712732933540736443937171223172364058848221655732569151518776601 * 1146568295304838357358521 := rfl
  have hBridge15 : (q11EdgeS002G025082F01LogP5 * (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625) (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625 : Int) * 2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 = (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625 : Int) * 2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 := rfl
  have hBridge19 : (q11EdgeS002G025082F01LogP5 * (q11EdgeS002G025082F01LogY ^ 2)) = q11EdgeS002G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01LogY ^ 2) 5 q11EdgeS002G025082F01LogP5 q11EdgeS002G025082F01LogP6 q11EdgeS002G025082F01LogP5_exact hBridge19
def q11EdgeS002G025082F01LogPositive : QI := ⟨((2989472746949 : Rat) / 1099511627776), ((2989472746951 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082F01LogPositive_exact : logPos q11EdgeS002G025082F01LogArgument q11EdgeS002G025082F01LogK = q11EdgeS002G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082F01LogArgument q11EdgeS002G025082F01LogK q11EdgeS002G025082F01LogDown q11EdgeS002G025082F01LogUp q11EdgeS002G025082F01LogY q11EdgeS002G025082F01LogH0 q11EdgeS002G025082F01LogP6 q11EdgeS002G025082F01LogPositive
    q11EdgeS002G025082F01LogDown_exact q11EdgeS002G025082F01LogUp_exact q11EdgeS002G025082F01LogY_exact q11EdgeS002G025082F01LogH0_exact q11EdgeS002G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01LogDown = N3.frac (521023479573) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082F01LogUp = N3.frac (1042046959147) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082F01LogY = N3.frac (-28732334315) (1070779293461) := rfl
  have hBridge7 : q11EdgeS002G025082F01LogH0 = N3.frac (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468) (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493) := rfl
  have hBridge8 : q11EdgeS002G025082F01LogP6 = N3.frac (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625) (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (521023479573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521023479572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1070779293461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1070779293460 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28732334315 : Int) * 1 < (0 : Int) * 1070779293461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28732334314 rfl
  have hBridge16 : q11EdgeS002G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082F01LogY) = N3.frac (28732334315) (1070779293461) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28732334315) (1070779293461))
  have hInt18 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28732334315 : Int) * (1373526816555174009792793564861739938585479618746633747518675444791042059443438047306255919955225460115297931154990554909468 : Int) * (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) = (-39464631683880936292365628583388148668025568610447022114567884585717545769154964808194130283101417751232438603773042704326199134794420 : Int) * 1070779293461 * 1373197099667665744588980613888817704118580602379538744051459923922943730355648459657658448292781817607422670422002512184493 := rfl
  have hBridge22 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0) = N3.frac (-39464631683880936292365628583388148668025568610447022114567884585717545769154964808194130283101417751232438603773042704326199134794420) (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-39464631683880936292365628583388148668025568610447022114567884585717545769154964808194130283101417751232438603773042704326199134794420 : Int) * (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) = (-78929263367761872584731257166776297336051137220894044229135769171435091538309929616388260566202835502464877207546085408652398269588840 : Int) * 1 * 1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) = N3.frac (-78929263367761872584731257166776297336051137220894044229135769171435091538309929616388260566202835502464877207546085408652398269588840) (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2432761508545367910518956108412349176731765868086563002511187381640954197529652200119074756031022329363127492035963159502937812102238835237846361412761095781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28732334315 : Int) * (316556278967781004062606648665355518262114964300791075477836879366536189727070170943034643239952297271904143196488984619140625 : Int) * (2432761508545367910518956108412349176731765868086563002511187381640954197529652200119074756031022329363127492035963159502937812102238835237846361412761095781 : Int) = (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 1070779293461 * 2271954195791491670411932824285992374654487629665849547984517048388693334792069585510681590207589227519203491124674139635667229633470547862767121 := rfl
  have hBridge32 : ((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) = N3.frac (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875) (2432761508545367910518956108412349176731765868086563002511187381640954197529652200119074756031022329363127492035963159502937812102238835237846361412761095781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1070779293461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28732334315 : Int) * (-28732334315 : Int) * (1146568295304838357358521 : Int) = (825547035188926519225 : Int) * 1070779293461 * 1070779293461 := rfl
  have hBridge37 : (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) = N3.frac (825547035188926519225) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082F01LogY ^ 2) = (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogY) := pow_two q11EdgeS002G025082F01LogY
  have hBridge39 : (q11EdgeS002G025082F01LogY ^ 2) = N3.frac (825547035188926519225) (1146568295304838357358521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1146568295304838357358521 - (825547035188926519225 : Int) * 1) * (1146568295304838357358521 : Int) = (1145742748269649430839296 : Int) * 1 * 1146568295304838357358521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2)) = N3.frac (1145742748269649430839296) (1146568295304838357358521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2432761508545367910518956108412349176731765868086563002511187381640954197529652200119074756031022329363127492035963159502937812102238835237846361412761095781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1146568295304838357358521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2431009882358837603612101478423898326139299605877795917474970051765430257361722499878780089039573849414688783042957643469892418651442633124432935353430573056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1145742748269649430839296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 1146568295304838357358521 * (2431009882358837603612101478423898326139299605877795917474970051765430257361722499878780089039573849414688783042957643469892418651442633124432935353430573056 : Int) = (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 2432761508545367910518956108412349176731765868086563002511187381640954197529652200119074756031022329363127492035963159502937812102238835237846361412761095781 * (1145742748269649430839296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))) = N3.frac (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875) (2431009882358837603612101478423898326139299605877795917474970051765430257361722499878780089039573849414688783042957643469892418651442633124432935353430573056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2431009882358837603612101478423898326139299605877795917474970051765430257361722499878780089039573849414688783042957643469892418651442633124432935353430573056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * (1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 : Int) = (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 1 * 2431009882358837603612101478423898326139299605877795917474970051765430257361722499878780089039573849414688783042957643469892418651442633124432935353430573056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2)))) = N3.frac (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875) (1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G025082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1042046959147 : Int) * 549755813888 - (521023479573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1042046959146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (521023479573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1042046959146 : Int) = (1 : Int) * 1099511627776 * (521023479573 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) / q11EdgeS002G025082F01LogDown) = N3.frac (1) (1042046959146) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-78929263367761872584731257166776297336051137220894044229135769171435091538309929616388260566202835502464877207546085408652398269588840 : Int) * 1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 - (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273) * (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) = (-15072105188313075576857327222216100682773992653508521054945553450418894110933804898883185880086850409811934711110790322016925604416673618240838276455721337565 : Int) * 1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 * 1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) = N3.frac (-15072105188313075576857327222216100682773992653508521054945553450418894110933804898883185880086850409811934711110790322016925604416673618240838276455721337565) (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15072105188313075576857327222216100682773992653508521054945553450418894110933804898883185880086850409811934711110790322016925604416673618240838276455721337565 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) * (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Int) = (364026979066757350919905602342094223169412665293215771501867946446298907419182011653853102943486489215875759999523102602527865483870583770144272337099682905297752200969948287 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogK : Rat) * L2.lo)) = N3.frac (364026979066757350919905602342094223169412665293215771501867946446298907419182011653853102943486489215875759999523102602527865483870583770144272337099682905297752200969948287) (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-78929263367761872584731257166776297336051137220894044229135769171435091538309929616388260566202835502464877207546085408652398269588840 : Int) * 1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 + (9095400836814686922433187419794743309037174953254619399597607590995643226784448756999470190197064169868612298955154240292041385498046875 : Int) * 1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273) * (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) = (-15072105188313075572655252035607715324609860065563349646170378622015259948319710191843198709312435084078179483239746675537626722299392359225915156355623681315 : Int) * 1470391020164837523898101145586094264824721887178142271718497573963766498997480955882720475200602516323903416503665712705678458220500273 * 1215504941179418801806050739211949163069649802938897958737485025882715128680861249939390044519786924707344391521478821734946209325721316562216467676715286528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) = N3.frac (-15072105188313075572655252035607715324609860065563349646170378622015259948319710191843198709312435084078179483239746675537626722299392359225915156355623681315) (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1042046959146 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15072105188313075572655252035607715324609860065563349646170378622015259948319710191843198709312435084078179483239746675537626722299392359225915156355623681315 : Int) * 1042046959146 + (1 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) * (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) = (-15072105188043623568647143077984420909386717255118748315920756316604439988920042215217082549658073345305009697763203899347934523891395744759835112439076617507 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 * 1042046959146 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) / q11EdgeS002G025082F01LogDown)) = N3.frac (-15072105188043623568647143077984420909386717255118748315920756316604439988920042215217082549658073345305009697763203899347934523891395744759835112439076617507) (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15072105188043623568647143077984420909386717255118748315920756316604439988920042215217082549658073345305009697763203899347934523891395744759835112439076617507 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968) * (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Int) = (364026979066885835650308220135120891120164955199441745473092327679385491432113453365079438521131739946128465294362899403665111281166690253968093148101275167833556957198054273 : Int) * 280781641412445743217197720757960256669089104478885428468359040978907194725278948735999100284070779607396554441461607820772574354241624125872004033321231187968 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) / q11EdgeS002G025082F01LogDown)) + ((q11EdgeS002G025082F01LogK : Rat) * L2.hi)) = N3.frac (364026979066885835650308220135120891120164955199441745473092327679385491432113453365079438521131739946128465294362899403665111281166690253968093148101275167833556957198054273) (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2989472746949 : Int) * 133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 ≤ (364026979066757350919905602342094223169412665293215771501867946446298907419182011653853102943486489215875759999523102602527865483870583770144272337099682905297752200969948287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70988396397946944816669313043444320545291327633859534137209449564810315223049298574432897076475230280877406522304890601155627852916600615575791339564760442354527097912819712 rfl
  have hInt115 : (364026979066757350919905602342094223169412665293215771501867946446298907419182011653853102943486489215875759999523102602527865483870583770144272337099682905297752200969948287 : Int) * 1099511627776 < ((2989472746949 : Int)+1) * 133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62898723568772560120120066437852341150708344530525988928528771116812759654345830026640892655537890183159799384306364959134028955098089843614579236016423557645472902087180287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogK : Rat) * L2.lo))) = N3.frac (2989472746949) 1099511627776 := root129_rdn_cert (2989472746949 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2989472746951 : Int)-1) * 133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 < (364026979066885835650308220135120891120164955199441745473092327679385491432113453365079438521131739946128465294362899403665111281166690253968093148101275167833556957198054273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78371731500570245342212273871248137403266693461400404400887285688814949746585334109709974840266796373759194579184529607322950541058942864490578272573005444842213726222286847 rfl
  have hInt119 : (364026979066885835650308220135120891120164955199441745473092327679385491432113453365079438521131739946128465294362899403665111281166690253968093148101275167833556957198054273 : Int) * 1099511627776 ≤ (2989472746951 : Int) * 133887119966719504936789379481296661695999672164385523065738220681623074877395128601073789732013120464037205906611255560289656808014690459190370575581184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55515388466149259594577105610048524292732978702985118664850934992808125130809794491363814891746324090278011327426725952966706266955747594699792303008178555157786273777713152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) / q11EdgeS002G025082F01LogDown)) + ((q11EdgeS002G025082F01LogK : Rat) * L2.hi))) = N3.frac (2989472746951) 1099511627776 := root129_rup_cert (2989472746951 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082F01LogPositive.lo = N3.frac (2989472746949) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G025082F01LogPositive.hi = N3.frac (2989472746951) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2989472746949 : Int) * 1099511627776 = (2989472746949 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogK : Rat) * L2.lo))) = q11EdgeS002G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2989472746951 : Int) * 1099511627776 = (2989472746951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082F01LogY * q11EdgeS002G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082F01LogY) * q11EdgeS002G025082F01LogP6) / ((1 : Rat) - (q11EdgeS002G025082F01LogY ^ 2))))) + ((q11EdgeS002G025082F01LogUp - q11EdgeS002G025082F01LogDown) / q11EdgeS002G025082F01LogDown)) + ((q11EdgeS002G025082F01LogK : Rat) * L2.hi))) = q11EdgeS002G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082F01LogValue : QI := ⟨((2989472746949 : Rat) / 1099511627776), ((2989472746951 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082F01LogValue_exact : logI q11EdgeS002G025082F01LogArgument = q11EdgeS002G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082F01LogArgument q11EdgeS002G025082F01LogK q11EdgeS002G025082F01LogPositive q11EdgeS002G025082F01LogValue q11EdgeS002G025082F01LogK_exact q11EdgeS002G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01LogArgument = N3.frac (384096969044783150575481591566982100374559001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (384096969044783150575481591566982100374559001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384096969044783150575481591566982100374559000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F01LogPositive.lo = N3.frac (2989472746949) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082F01LogPositive.hi = N3.frac (2989472746951) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G025082F01LogValue.lo = N3.frac (2989472746949) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082F01LogValue.hi = N3.frac (2989472746951) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2989472746949 : Int) * 1099511627776 = (2989472746949 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082F01LogPositive.lo = q11EdgeS002G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2989472746951 : Int) * 1099511627776 = (2989472746951 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G025082F01LogPositive.hi = q11EdgeS002G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082F01AtanMagnitude : Rat := ((19576383632104252154501 : Rat) / 928532677650000000000)
def q11EdgeS002G025082F01AtanReduced : Rat := ((928532677650000000000 : Rat) / 19576383632104252154501)
def q11EdgeS002G025082F01AtanRatio : Rat := ((928532677650000000000 : Rat) / 19576383632104252154501)
def q11EdgeS002G025082F01AtanDown : Rat := ((52151229513 : Rat) / 1099511627776)
def q11EdgeS002G025082F01AtanUp : Rat := ((26075614757 : Rat) / 549755813888)
def q11EdgeS002G025082F01AtanIndex : Nat := 0
theorem q11EdgeS002G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082F01AtanArgument = q11EdgeS002G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082F01AtanArgument = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (19576383632104252154501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19576383632104252154501 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082F01AtanMagnitude = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19576383632104252154501 : Int) * 928532677650000000000 = (19576383632104252154501 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082F01AtanArgument = q11EdgeS002G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082F01AtanMagnitude = q11EdgeS002G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G025082F01AtanMagnitude = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (19576383632104252154501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18647850954454252154500 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (19576383632104252154501 : Int) = (928532677650000000000 : Int) * 1 * (19576383632104252154501 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082F01AtanMagnitude) = N3.frac (928532677650000000000) (19576383632104252154501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082F01AtanReduced = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hInt14 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 19576383632104252154501 = (928532677650000000000 : Int) * 19576383632104252154501 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082F01AtanMagnitude) = q11EdgeS002G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082F01AtanIndex_exact : atIdx q11EdgeS002G025082F01AtanReduced = q11EdgeS002G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G025082F01AtanReduced = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19576383632104252154501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19576383632104252154500 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 19576383632104252154501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12148122210904252154500 rfl
  have hBridge13 : q11EdgeS002G025082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082F01AtanIndex]
theorem q11EdgeS002G025082F01AtanRatio_exact : (q11EdgeS002G025082F01AtanReduced - (q11EdgeS002G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082F01AtanReduced * ((q11EdgeS002G025082F01AtanIndex : Rat) / 4)) = q11EdgeS002G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G025082F01AtanReduced = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 19576383632104252154501) * (19576383632104252154501 : Int) = (928532677650000000000 : Int) * 19576383632104252154501 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082F01AtanReduced - ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (19576383632104252154501) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19576383632104252154501 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082F01AtanReduced * ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082F01AtanReduced * ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (19576383632104252154501 : Int) = (928532677650000000000 : Int) * 19576383632104252154501 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F01AtanReduced - ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F01AtanReduced * ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (19576383632104252154501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082F01AtanRatio = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hInt35 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19576383632104252154501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 19576383632104252154501 = (928532677650000000000 : Int) * 19576383632104252154501 := rfl
  have hBridge38 : ((q11EdgeS002G025082F01AtanReduced - ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082F01AtanReduced * ((q11EdgeS002G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082F01AtanDown_exact : rdn q11EdgeS002G025082F01AtanRatio = q11EdgeS002G025082F01AtanDown := by
  have hBridge1 : q11EdgeS002G025082F01AtanRatio = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hInt2 : 0 < (19576383632104252154501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52151229513 : Int) * 19576383632104252154501 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13753985153793613011987 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((52151229513 : Int)+1) * 19576383632104252154501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5822398478310639142513 rfl
  have hBridge5 : (rdn q11EdgeS002G025082F01AtanRatio) = N3.frac (52151229513) 1099511627776 := root129_rdn_cert (52151229513 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52151229513 : Int) * 1099511627776 = (52151229513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082F01AtanRatio) = q11EdgeS002G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082F01AtanUp_exact : rup q11EdgeS002G025082F01AtanRatio = q11EdgeS002G025082F01AtanUp := by
  have hBridge1 : q11EdgeS002G025082F01AtanRatio = N3.frac (928532677650000000000) (19576383632104252154501) := rfl
  have hInt2 : 0 < (19576383632104252154501 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52151229514 : Int)-1) * 19576383632104252154501 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13753985153793613011986 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (52151229514 : Int) * 19576383632104252154501 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5822398478310639142514 rfl
  have hBridge5 : (rup q11EdgeS002G025082F01AtanRatio) = N3.frac (52151229514) 1099511627776 := root129_rup_cert (52151229514 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082F01AtanUp = N3.frac (26075614757) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52151229514 : Int) * 549755813888 = (26075614757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082F01AtanRatio) = q11EdgeS002G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082F01AtanH0 : Rat := ((993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G025082F01AtanH1 : Rat := ((821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G025082F01AtanH2 : Rat := ((135828985214362820429410369107364037640927813624439047174676030112728284557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G025082F01AtanH3 : Rat := ((16048439320982272582395150991837467782547476566631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G025082F01AtanH4 : Rat := ((13273706259103462501813415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082F01AtanP1 : Rat := ((2719750739717602217169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082F01AtanP2 : Rat := ((7397044086194444442421805417867864638374561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082F01AtanP3 : Rat := ((20118116125151055206721121110492406182345056231723736373887037809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082F01AtanP4 : Rat := ((54716261213104203621781375208553220507871857545015722502411384840134881537488131942721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082F01AtanP5 : Rat := ((148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082F01AtanP6 : Rat := ((404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082F01AtanH6_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 6 0 = q11EdgeS002G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082F01AtanH5_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 5 1 = q11EdgeS002G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2719750739717602217169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH6)) = q11EdgeS002G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 5 0 q11EdgeS002G025082F01AtanH6 q11EdgeS002G025082F01AtanH5 q11EdgeS002G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3453cb4177f6be33 : q11EdgeS002G025082F01AtanH4 = N3.frac (13273706259103462501813415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanH4_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 4 2 = q11EdgeS002G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH4 = N3.frac (13273706259103462501813415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3453cb4177f6be33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2719750739717602217169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2719750739717602217169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH5) = N3.frac (-2719750739717602217169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2719750739717602217169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13273706259103462501813415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH5)) = N3.frac (13273706259103462501813415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13273706259103462501813415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13273706259103462501813415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH5)) = q11EdgeS002G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 4 1 q11EdgeS002G025082F01AtanH5 q11EdgeS002G025082F01AtanH4 q11EdgeS002G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8af69848251f8d65 : q11EdgeS002G025082F01AtanH3 = N3.frac (16048439320982272582395150991837467782547476566631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanH3_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 3 3 = q11EdgeS002G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH3 = N3.frac (16048439320982272582395150991837467782547476566631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8af69848251f8d65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH4 = N3.frac (13273706259103462501813415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3453cb4177f6be33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2719750739717602217169 : Int) * (13273706259103462501813415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4011241379665645406483166863092204809683058015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH4) = N3.frac (-4011241379665645406483166863092204809683058015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4011241379665645406483166863092204809683058015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16048439320982272582395150991837467782547476566631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH4)) = N3.frac (16048439320982272582395150991837467782547476566631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16048439320982272582395150991837467782547476566631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16048439320982272582395150991837467782547476566631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH4)) = q11EdgeS002G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 3 2 q11EdgeS002G025082F01AtanH4 q11EdgeS002G025082F01AtanH3 q11EdgeS002G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10944c3d9fd21a6e : q11EdgeS002G025082F01AtanH2 = N3.frac (135828985214362820429410369107364037640927813624439047174676030112728284557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanH2_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 2 4 = q11EdgeS002G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH2 = N3.frac (135828985214362820429410369107364037640927813624439047174676030112728284557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10944c3d9fd21a6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH3 = N3.frac (16048439320982272582395150991837467782547476566631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8af69848251f8d65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2719750739717602217169 : Int) * (16048439320982272582395150991837467782547476566631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-43647754714554589700707689968137615557689286996722520137529477360687639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH3) = N3.frac (-43647754714554589700707689968137615557689286996722520137529477360687639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-43647754714554589700707689968137615557689286996722520137529477360687639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135828985214362820429410369107364037640927813624439047174676030112728284557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH3)) = N3.frac (135828985214362820429410369107364037640927813624439047174676030112728284557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135828985214362820429410369107364037640927813624439047174676030112728284557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135828985214362820429410369107364037640927813624439047174676030112728284557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH3)) = q11EdgeS002G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 2 3 q11EdgeS002G025082F01AtanH3 q11EdgeS002G025082F01AtanH2 q11EdgeS002G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af01ddcd947c03f8 : q11EdgeS002G025082F01AtanH1 = N3.frac (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanH1_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 1 5 = q11EdgeS002G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH1 = N3.frac (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af01ddcd947c03f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH2 = N3.frac (135828985214362820429410369107364037640927813624439047174676030112728284557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10944c3d9fd21a6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2719750739717602217169 : Int) * (135828985214362820429410369107364037640927813624439047174676030112728284557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-369420983011854535222655227397761201242740334567068138368958061121124309668275863628761142959133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH2) = N3.frac (-369420983011854535222655227397761201242740334567068138368958061121124309668275863628761142959133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-369420983011854535222655227397761201242740334567068138368958061121124309668275863628761142959133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH2)) = N3.frac (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH2)) = q11EdgeS002G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 1 4 q11EdgeS002G025082F01AtanH2 q11EdgeS002G025082F01AtanH1 q11EdgeS002G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_04a4ac056fd11fd0 : q11EdgeS002G025082F01AtanH0 = N3.frac (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanH0_exact : hsum (-q11EdgeS002G025082F01AtanDown ^ 2) 0 6 = q11EdgeS002G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge8 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (-2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082F01AtanH0 = N3.frac (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04a4ac056fd11fd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082F01AtanH1 = N3.frac (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af01ddcd947c03f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2719750739717602217169 : Int) * (821246745880514818116415391193084280518313020103610112014504144828191221496541784167954120041704361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-744528814866401289319751699621287838901239631779846011484410504365924240704460836185664158895498361689956069066405458003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH1) = N3.frac (-744528814866401289319751699621287838901239631779846011484410504365924240704460836185664158895498361689956069066405458003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-744528814866401289319751699621287838901239631779846011484410504365924240704460836185664158895498361689956069066405458003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH1)) = N3.frac (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082F01AtanDown ^ 2)) * q11EdgeS002G025082F01AtanH1)) = q11EdgeS002G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082F01AtanDown ^ 2) 0 5 q11EdgeS002G025082F01AtanH1 q11EdgeS002G025082F01AtanH0 q11EdgeS002G025082F01AtanH1_exact hBridge33
theorem q11EdgeS002G025082F01AtanP0_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5329c32c3674332f : q11EdgeS002G025082F01AtanP1 = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP1_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP1 = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5329c32c3674332f
  have hBridge2 : q11EdgeS002G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP0 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2719750739717602217169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2719750739717602217169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP0 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 0 q11EdgeS002G025082F01AtanP0 q11EdgeS002G025082F01AtanP1 q11EdgeS002G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0962ad3a635ae0ad : q11EdgeS002G025082F01AtanP2 = N3.frac (7397044086194444442421805417867864638374561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP2_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP2 = N3.frac (7397044086194444442421805417867864638374561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0962ad3a635ae0ad
  have hBridge2 : q11EdgeS002G025082F01AtanP1 = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5329c32c3674332f
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2719750739717602217169 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7397044086194444442421805417867864638374561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP1 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (7397044086194444442421805417867864638374561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7397044086194444442421805417867864638374561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7397044086194444442421805417867864638374561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP1 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 1 q11EdgeS002G025082F01AtanP1 q11EdgeS002G025082F01AtanP2 q11EdgeS002G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_367d85fff4844970 : q11EdgeS002G025082F01AtanP3 = N3.frac (20118116125151055206721121110492406182345056231723736373887037809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP3_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP3 = N3.frac (20118116125151055206721121110492406182345056231723736373887037809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_367d85fff4844970
  have hBridge2 : q11EdgeS002G025082F01AtanP2 = N3.frac (7397044086194444442421805417867864638374561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0962ad3a635ae0ad
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7397044086194444442421805417867864638374561 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20118116125151055206721121110492406182345056231723736373887037809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP2 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (20118116125151055206721121110492406182345056231723736373887037809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20118116125151055206721121110492406182345056231723736373887037809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20118116125151055206721121110492406182345056231723736373887037809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP2 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 2 q11EdgeS002G025082F01AtanP2 q11EdgeS002G025082F01AtanP3 q11EdgeS002G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49d7305c04d9d11a : q11EdgeS002G025082F01AtanP4 = N3.frac (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP4_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP4 = N3.frac (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49d7305c04d9d11a
  have hBridge2 : q11EdgeS002G025082F01AtanP3 = N3.frac (20118116125151055206721121110492406182345056231723736373887037809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_367d85fff4844970
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20118116125151055206721121110492406182345056231723736373887037809 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP3 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP3 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 3 q11EdgeS002G025082F01AtanP3 q11EdgeS002G025082F01AtanP4 q11EdgeS002G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6deb9044d58ddc93 : q11EdgeS002G025082F01AtanP5 = N3.frac (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP5_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP5 = N3.frac (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6deb9044d58ddc93
  have hBridge2 : q11EdgeS002G025082F01AtanP4 = N3.frac (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_49d7305c04d9d11a
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54716261213104203621781375208553220507871857545015722502411384840134881537488131942721 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP4 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP4 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 4 q11EdgeS002G025082F01AtanP4 q11EdgeS002G025082F01AtanP5 q11EdgeS002G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4ad25345a8f6a80f : q11EdgeS002G025082F01AtanP6 = N3.frac (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanP6_exact : (q11EdgeS002G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G025082F01AtanP6 = N3.frac (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4ad25345a8f6a80f
  have hBridge2 : q11EdgeS002G025082F01AtanP5 = N3.frac (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6deb9044d58ddc93
  have hBridge3 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52151229513 : Int) * (52151229513 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2719750739717602217169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082F01AtanDown ^ 2) = (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanDown) := pow_two q11EdgeS002G025082F01AtanDown
  have hBridge10 : (q11EdgeS002G025082F01AtanDown ^ 2) = N3.frac (2719750739717602217169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148814591908921704646068105835923255348162120684543442234594096893665095631489308663261592493939600910776849 : Int) * (2719750739717602217169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082F01AtanP5 * (q11EdgeS002G025082F01AtanDown ^ 2)) = N3.frac (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082F01AtanP5 * (q11EdgeS002G025082F01AtanDown ^ 2)) = q11EdgeS002G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082F01AtanDown ^ 2) 5 q11EdgeS002G025082F01AtanP5 q11EdgeS002G025082F01AtanP6 q11EdgeS002G025082F01AtanP5_exact hBridge19
def q11EdgeS002G025082F01AtanSeries : QI := ⟨((814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Rat) / (5005 * 2 ^ 520)), ((814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G025082F01AtanShifted : QI := ⟨((814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Rat) / (5005 * 2 ^ 520)), ((814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G025082F01AtanPositive : QI := ⟨((499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G025082F01AtanValue : QI := ⟨((837498326301 : Rat) / 549755813888), ((418749163151 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_eb6f5aa36270bd70 : q11EdgeS002G025082F01AtanSeries.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c7ddb921e44c710d : q11EdgeS002G025082F01AtanSeries.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanSeries_exact : atser q11EdgeS002G025082F01AtanRatio = q11EdgeS002G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082F01AtanRatio q11EdgeS002G025082F01AtanDown q11EdgeS002G025082F01AtanUp q11EdgeS002G025082F01AtanH0 q11EdgeS002G025082F01AtanP6 q11EdgeS002G025082F01AtanSeries
    q11EdgeS002G025082F01AtanDown_exact q11EdgeS002G025082F01AtanUp_exact q11EdgeS002G025082F01AtanH0_exact q11EdgeS002G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01AtanDown = N3.frac (52151229513) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082F01AtanUp = N3.frac (26075614757) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G025082F01AtanH0 = N3.frac (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_04a4ac056fd11fd0
  have hBridge7 : q11EdgeS002G025082F01AtanP6 = N3.frac (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4ad25345a8f6a80f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52151229513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52151229513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (52151229513 : Int) * (993421674248593405728209129521538283778035490607471206428319441763783410235779399096227796853957566741132765140441379491757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (51808161736927116519550163212139686914124453618929786678982288190303106158427964886704600606261080405479830292443484059996950598624341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) = N3.frac (51808161736927116519550163212139686914124453618929786678982288190303106158427964886704600606261080405479830292443484059996950598624341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52151229513 : Int) * (404738596425062908005225607657627927646484306189563487727630436567627248025902007163207962405984600987143233940985889588595520481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) = N3.frac (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat)) = N3.frac (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((51808161736927116519550163212139686914124453618929786678982288190303106158427964886704600606261080405479830292443484059996950598624341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) - ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat))) = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((51808161736927116519550163212139686914124453618929786678982288190303106158427964886704600606261080405479830292443484059996950598624341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21107615434932937020843725668297844379850360979644491933768413729082716557631391744415828496783578610824233155461406625429322135928323155753 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (814218917077044507576955671411374592036015684927026173973927748264465954476606752145196627562536396839323714781260807862541069090890288958720630136164611155113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) + ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat))) = N3.frac (814218917077044507576955671411374592036015684927026173973927748264465954476606752145196627562536396839323714781260807862541069090890288958720630136164611155113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26075614757 : Int) * 1099511627776 - (52151229513 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082F01AtanUp - q11EdgeS002G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((814218917077044507576955671411374592036015684927026173973927748264465954476606752145196627562536396839323714781260807862541069090890288958720630136164611155113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) + ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F01AtanUp - q11EdgeS002G025082F01AtanDown)) = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082F01AtanSeries.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb6f5aa36270bd70
  have hBridge52 : q11EdgeS002G025082F01AtanSeries.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ddb921e44c710d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) - ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat))) = q11EdgeS002G025082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanH0) + ((q11EdgeS002G025082F01AtanDown * q11EdgeS002G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G025082F01AtanUp - q11EdgeS002G025082F01AtanDown)) = q11EdgeS002G025082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9d91bff7e9493cf6 : q11EdgeS002G025082F01AtanShifted.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e62c979b8a0c2336 : q11EdgeS002G025082F01AtanShifted.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanShifted_exact : atanS q11EdgeS002G025082F01AtanReduced = q11EdgeS002G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082F01AtanReduced q11EdgeS002G025082F01AtanRatio q11EdgeS002G025082F01AtanIndex q11EdgeS002G025082F01AtanSeries q11EdgeS002G025082F01AtanShifted
    q11EdgeS002G025082F01AtanIndex_exact q11EdgeS002G025082F01AtanRatio_exact q11EdgeS002G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01AtanSeries.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb6f5aa36270bd70
  have hBridge5 : q11EdgeS002G025082F01AtanSeries.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7ddb921e44c710d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082F01AtanSeries.lo) = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082F01AtanSeries.hi) = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082F01AtanShifted.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d91bff7e9493cf6
  have hBridge17 : q11EdgeS002G025082F01AtanShifted.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e62c979b8a0c2336
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082F01AtanSeries.lo) = q11EdgeS002G025082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082F01AtanSeries.hi) = q11EdgeS002G025082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ce08bc6cee282917 : q11EdgeS002G025082F01AtanPositive.lo = N3.frac (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbb1e204d112658c : q11EdgeS002G025082F01AtanPositive.hi = N3.frac (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082F01AtanPositive_exact : atanP q11EdgeS002G025082F01AtanMagnitude = q11EdgeS002G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082F01AtanMagnitude q11EdgeS002G025082F01AtanReduced q11EdgeS002G025082F01AtanShifted q11EdgeS002G025082F01AtanPositive
    q11EdgeS002G025082F01AtanReduced_exact q11EdgeS002G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01AtanMagnitude = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (19576383632104252154501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18647850954454252154500 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082F01AtanShifted.lo = N3.frac (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d91bff7e9493cf6
  have hBridge24 : q11EdgeS002G025082F01AtanShifted.hi = N3.frac (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e62c979b8a0c2336
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (814218917092668859071287212529439486171130482287297907677965928874516035059531737697989554491238528885156492096915741652803709238482006076995468004122593485993 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F01AtanShifted.hi) = N3.frac (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (814218917077044491324091786513013085986346920337686001489149793938207165474928180751504878186364753639135772257905277527881539385607187378142585471355781225303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F01AtanShifted.lo) = N3.frac (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082F01AtanPositive.lo = N3.frac (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce08bc6cee282917
  have hBridge46 : q11EdgeS002G025082F01AtanPositive.hi = N3.frac (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbb1e204d112658c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082F01AtanShifted.hi) = q11EdgeS002G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082F01AtanShifted.lo) = q11EdgeS002G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082F01AtanValue_exact : atanI q11EdgeS002G025082F01AtanArgument = q11EdgeS002G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082F01AtanArgument q11EdgeS002G025082F01AtanMagnitude q11EdgeS002G025082F01AtanPositive q11EdgeS002G025082F01AtanValue
    q11EdgeS002G025082F01AtanMagnitude_exact q11EdgeS002G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01AtanArgument = N3.frac (19576383632104252154501) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (19576383632104252154501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19576383632104252154501 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082F01AtanPositive.lo = N3.frac (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce08bc6cee282917
  have hBridge10 : q11EdgeS002G025082F01AtanPositive.hi = N3.frac (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bbb1e204d112658c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1674996652602 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108187419899001478216621862112657941565104258804062608378702941596704991597896223192566080464023619464781176859855004637578484609223583244977212181473294328901416527748661248 rfl
  have hInt13 : (499167183915854391642235163808527893804321702496060598277061672316360511218448197177410782520998687817803548105246239531554691982592905599897243152248336146308160213747124923 : Int) * 1099511627776 < ((1674996652602 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219478979951402322971698426539784733571781610004848177048574524349718001422211699751249255777799386666022580221313758470444162771019544599660973430223243271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G025082F01AtanPositive.lo) = N3.frac (1674996652602) 1099511627776 := root129_rdn_cert (1674996652602 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1674996652604 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 108187762547626580975403985140747050003210609163459899259013080214729716425910386370800962545372950568180047586602357660178921475680248222528802826561315007319828135344603135 rfl
  have hInt17 : (499167183916152402808485224972216756685858083181830973315588206284892157537258694098559917831880053528981455044615191600724224566767266312617014945759026201514360480184513861 : Int) * 1099511627776 ≤ (1674996652604 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219478637302777220212916303511695625133675259645450886168264385731693276594197536573014373696450055562623709494566405447843725904562879622109382785135222592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G025082F01AtanPositive.hi) = N3.frac (1674996652604) 1099511627776 := root129_rup_cert (1674996652604 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082F01AtanValue.lo = N3.frac (837498326301) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G025082F01AtanValue.hi = N3.frac (418749163151) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674996652602 : Int) * 549755813888 = (837498326301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082F01AtanPositive.lo) = q11EdgeS002G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674996652604 : Int) * 274877906944 = (418749163151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082F01AtanPositive.hi) = q11EdgeS002G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082F01 : EV := ⟨⟨((461582500935 : Rat) / 274877906944), ((1846330003745 : Rat) / 1099511627776)⟩, ⟨((2989472746949 : Rat) / 2199023255552), ((2989472746951 : Rat) / 2199023255552)⟩, ⟨((837498326301 : Rat) / 549755813888), ((418749163151 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G025082F01AtU_exact : edge q11EdgeS002G025082F01U q11EdgeS002G025082Y = q11EdgeS002G025082F01 := by
  refine q11Edge082_exact q11EdgeS002G025082F01U q11EdgeS002G025082Y q11EdgeS002G025082F01LogArgument q11EdgeS002G025082F01AtanArgument q11EdgeS002G025082F01LogValue q11EdgeS002G025082F01AtanValue q11EdgeS002G025082F01
    q11EdgeS002G025082F01LogArgument_exact q11EdgeS002G025082F01AtanArgument_exact q11EdgeS002G025082F01LogValue_exact q11EdgeS002G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082F01U = N3.frac (19576383632104252154501) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (19576383632104252154501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19576383632104252154501 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082F01LogValue.lo = N3.frac (2989472746949) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082F01LogValue.hi = N3.frac (2989472746951) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2989472746949 : Int) * (2199023255552 : Int) = (2989472746949 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) = N3.frac (2989472746949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2989472746951 : Int) * (2199023255552 : Int) = (2989472746951 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) = N3.frac (2989472746951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082F01AtanValue.lo = N3.frac (837498326301) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G025082F01AtanValue.hi = N3.frac (418749163151) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2989472746949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790449491397 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (790449491397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19576383632104252154501 : Int) * (790449491397 : Int) * (11067423759730006546935174922240000 : Int) = (15474142485389361676406356914327897 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (15474142485389361676406356914327897) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (837498326301 : Int) * (18878656795390977324875776 : Int) = (5305980918720394035703125 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.lo) = N3.frac (5305980918720394035703125) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15474142485389361676406356914327897 : Int) * 18878656795390977324875776 + (5305980918720394035703125 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (18584720739180005475896956914327897 : Int) * 11067423759730006546935174922240000 * 18878656795390977324875776 := rfl
  have hBridge57 : ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.lo)) = N3.frac (18584720739180005475896956914327897) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2989472746951 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (790449491399 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (790449491399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19576383632104252154501 : Int) * (790449491399 : Int) * (11067423759730006546935174922240000 : Int) = (15474142485428514443670565418636899 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (15474142485428514443670565418636899) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (418749163151 : Int) * (9439328397695488662437888 : Int) = (2652990459363364773984375 : Int) * 4395529812991381 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.hi) = N3.frac (2652990459363364773984375) (9439328397695488662437888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9439328397695488662437888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((15474142485428514443670565418636899 : Int) * 9439328397695488662437888 + (2652990459363364773984375 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (18584720739222872373871765418636899 : Int) * 11067423759730006546935174922240000 * 9439328397695488662437888 := rfl
  have hBridge77 : ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.hi)) = N3.frac (18584720739222872373871765418636899) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1846330003740 : Int) * 11067423759730006546935174922240000 ≤ (18584720739180005475896956914327897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3725911083010630800670798299267072 rfl
  have hInt80 : (18584720739180005475896956914327897 : Int) * 1099511627776 < ((1846330003740 : Int)+1) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7341512676719375746264376622972927 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.lo))) = N3.frac (1846330003740) 1099511627776 := root129_rdn_cert (1846330003740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1846330003745 : Int)-1) * 11067423759730006546935174922240000 < (18584720739222872373871765418636899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6588868814080021027608797720346623 rfl
  have hInt84 : (18584720739222872373871765418636899 : Int) * 1099511627776 ≤ (1846330003745 : Int) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4478554945649985519326377201893376 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.hi))) = N3.frac (1846330003745) 1099511627776 := root129_rup_cert (1846330003745 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082F01.g.lo = N3.frac (461582500935) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1846330003740 : Int) * 274877906944 = (461582500935 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.lo))) = q11EdgeS002G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082F01.g.hi = N3.frac (1846330003745) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1846330003745 : Int) * 1099511627776 = (1846330003745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082F01AtanValue.hi))) = q11EdgeS002G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082F01.l.lo = N3.frac (2989472746949) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2989472746949 : Int) * 2199023255552 = (2989472746949 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.lo) = q11EdgeS002G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082F01.l.hi = N3.frac (2989472746951) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2989472746951 : Int) * 2199023255552 = (2989472746951 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082F01LogValue.hi) = q11EdgeS002G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082F01.a.lo = N3.frac (837498326301) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837498326301 : Int) * 549755813888 = (837498326301 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G025082F01AtanValue.lo = q11EdgeS002G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082F01.a.hi = N3.frac (418749163151) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418749163151 : Int) * 274877906944 = (418749163151 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G025082F01AtanValue.hi = q11EdgeS002G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082F01_exact : edge (q11EdgeS002G025082X + frequencyEdge 1) q11EdgeS002G025082Y = q11EdgeS002G025082F01 := by
  rw [q11EdgeS002G025082F01U_exact]
  exact q11EdgeS002G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
