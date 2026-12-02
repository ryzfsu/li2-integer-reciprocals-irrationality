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
def q11EdgeS002G025082P08U : Rat := ((5735959133447641230751 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082P08LogArgument : Rat := ((33763400114045294110390000469234270028024001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082P08AtanArgument : Rat := ((5735959133447641230751 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082P08U_exact : q11EdgeS002G025082X - pinnedEdge 8 = q11EdgeS002G025082P08U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (40 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (5735959133447641230751 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 8) = N3.frac (5735959133447641230751) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P08U = N3.frac (5735959133447641230751) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5735959133447641230751 : Int) * 5032881635875131245000 = (5735959133447641230751 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 8) = q11EdgeS002G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P08LogArgument_exact : q11EdgeS002G025082P08U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P08LogArgument := by
  have hBridge1 : q11EdgeS002G025082P08U = N3.frac (5735959133447641230751) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5735959133447641230751 : Int) * (5735959133447641230751 : Int) * (25329897560729137168116225845975250025000000 : Int) = (32901227180581415300867500469234270028024001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082P08U * q11EdgeS002G025082P08U) = N3.frac (32901227180581415300867500469234270028024001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08U ^ 2) = (q11EdgeS002G025082P08U * q11EdgeS002G025082P08U) := pow_two q11EdgeS002G025082P08U
  have hBridge8 : (q11EdgeS002G025082P08U ^ 2) = N3.frac (32901227180581415300867500469234270028024001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32901227180581415300867500469234270028024001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P08U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P08LogArgument = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 = (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P08U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P08AtanArgument_exact : q11EdgeS002G025082P08U / q11EdgeS002G025082Y = q11EdgeS002G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P08U = N3.frac (5735959133447641230751) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5735959133447641230751 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (5735959133447641230751 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P08U / q11EdgeS002G025082Y) = N3.frac (5735959133447641230751) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P08AtanArgument = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5735959133447641230751 : Int) * 928532677650000000000 = (5735959133447641230751 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P08U / q11EdgeS002G025082Y) = q11EdgeS002G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P08LogK : Int := 0
def q11EdgeS002G025082P08LogDown : Rat := ((1465590254743 : Rat) / 1099511627776)
def q11EdgeS002G025082P08LogUp : Rat := ((183198781843 : Rat) / 137438953472)
def q11EdgeS002G025082P08LogY : Rat := ((366078626967 : Rat) / 2565101882519)
theorem q11EdgeS002G025082P08LogK_exact : logRed q11EdgeS002G025082P08LogArgument = q11EdgeS002G025082P08LogK := by
  have hBridge1 : q11EdgeS002G025082P08LogArgument = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3969297353494859922230175544460770052023999 : Int) * 33763400114045294110390000469234270028024001 + (5290861299235758692287414703802891601536824 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P08LogArgument.num = (33763400114045294110390000469234270028024001 : Int) ∧ q11EdgeS002G025082P08LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-3969297353494859922230175544460770052023999) (5290861299235758692287414703802891601536824) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33763400114045294110390000469234270028024001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33763400114045294110390000469234270028024001 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33763400114045294110390000469234270028024001 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33763400114045294110390000469234270028024001 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P08LogArgument / pow2z (0 : Int)) = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (33763400114045294110390000469234270028024001 : Int) * 3 ≤ (4 : Int) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29389900780666341294901976198190015927997 rfl
  have hBridge42 : (q11EdgeS002G025082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt45 : (2 : Int) * 25329897560729137168116225845975250025000000 ≤ (33763400114045294110390000469234270028024001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50630405220677607994937549715752310034072003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33763400114045294110390000469234270028024001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G025082P08LogDown_exact : rdn (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK) = q11EdgeS002G025082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogArgument = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33763400114045294110390000469234270028024001 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK) = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25329897560729137168116225845975250025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1465590254743 : Int) * 25329897560729137168116225845975250025000000 ≤ (33763400114045294110390000469234270028024001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3214912465526195086588681382931357731251776 rfl
  have hInt18 : (33763400114045294110390000469234270028024001 : Int) * 1099511627776 < ((1465590254743 : Int)+1) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22114985095202942081527544463043892293748223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK)) = N3.frac (1465590254743) 1099511627776 := root129_rdn_cert (1465590254743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P08LogDown = N3.frac (1465590254743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465590254743 : Int) * 1099511627776 = (1465590254743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK)) = q11EdgeS002G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P08LogUp_exact : rup (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK) = q11EdgeS002G025082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogArgument = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33763400114045294110390000469234270028024001 : Int) * 1 * (25329897560729137168116225845975250025000000 : Int) = (33763400114045294110390000469234270028024001 : Int) * 25329897560729137168116225845975250025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK) = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25329897560729137168116225845975250025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1465590254744 : Int)-1) * 25329897560729137168116225845975250025000000 < (33763400114045294110390000469234270028024001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3214912465526195086588681382931357731251775 rfl
  have hInt18 : (33763400114045294110390000469234270028024001 : Int) * 1099511627776 ≤ (1465590254744 : Int) * 25329897560729137168116225845975250025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22114985095202942081527544463043892293748224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK)) = N3.frac (1465590254744) 1099511627776 := root129_rup_cert (1465590254744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P08LogUp = N3.frac (183198781843) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1465590254744 : Int) * 137438953472 = (183198781843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P08LogArgument / pow2z q11EdgeS002G025082P08LogK)) = q11EdgeS002G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P08LogY_exact : logCoordinate q11EdgeS002G025082P08LogDown = q11EdgeS002G025082P08LogY := by
  have hBridge1 : q11EdgeS002G025082P08LogDown = N3.frac (1465590254743) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1465590254743 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (366078626967 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P08LogDown - (1 : Rat)) = N3.frac (366078626967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1465590254743 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2565101882519 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P08LogDown + (1 : Rat)) = N3.frac (2565101882519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366078626967 : Int) * 1099511627776 * (2565101882519 : Int) = (366078626967 : Int) * 1099511627776 * (2565101882519 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P08LogDown - (1 : Rat)) / (q11EdgeS002G025082P08LogDown + (1 : Rat))) = N3.frac (366078626967) (2565101882519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P08LogDown = ((q11EdgeS002G025082P08LogDown - (1 : Rat)) / (q11EdgeS002G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P08LogDown = N3.frac (366078626967) (2565101882519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt23 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (366078626967 : Int) * 2565101882519 = (366078626967 : Int) * 2565101882519 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P08LogDown = q11EdgeS002G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P08LogH0 : Rat := ((4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892 : Rat) / 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385)
def q11EdgeS002G025082P08LogH1 : Rat := ((730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489 : Rat) / 2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355)
def q11EdgeS002G025082P08LogH2 : Rat := ((22258271996267890634322412308714285436390268939718589911787980546791664252512 : Rat) / 109670152136393674532500694649120169334638385221344832732030756619732915339185)
def q11EdgeS002G025082P08LogH3 : Rat := ((483893669080063142514271490776840461740232215835415 : Rat) / 3333567111539027516411912855786701293120758114324717)
def q11EdgeS002G025082P08LogH4 : Rat := ((73583346394826089912210772 : Rat) / 651395019102549250100750739)
def q11EdgeS002G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P08LogP1 : Rat := ((134013561122043939619089 : Rat) / 6579747667702517677785361)
def q11EdgeS002G025082P08LogP2 : Rat := ((17959634564611806908540924129605841686413189921 : Rat) / 43293079370636720992362504620606510300269585900321)
def q11EdgeS002G025082P08LogP3 : Rat := ((2406834584454177382842357680836010421477412513976338084313794154001969 : Rat) / 284857538016606946837664141945766673596463338237259305797482484726579000881)
def q11EdgeS002G025082P08LogP4 : Rat := ((322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241 : Rat) / 1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041)
def q11EdgeS002G025082P08LogP5 : Rat := ((43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449 : Rat) / 12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801)
def q11EdgeS002G025082P08LogP6 : Rat := ((5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961 : Rat) / 81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161)
theorem q11EdgeS002G025082P08LogH6_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 6 0 = q11EdgeS002G025082P08LogH6 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P08LogH5_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 5 1 = q11EdgeS002G025082P08LogH5 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6579747667702517677785361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH6)) = q11EdgeS002G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 5 0 q11EdgeS002G025082P08LogH6 q11EdgeS002G025082P08LogH5 q11EdgeS002G025082P08LogH6_exact hBridge32
theorem q11EdgeS002G025082P08LogH4_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 4 2 = q11EdgeS002G025082P08LogH4 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH4 = N3.frac (73583346394826089912210772) (651395019102549250100750739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72377224344727694455638971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (1 : Int) * (72377224344727694455638971 : Int) = (134013561122043939619089 : Int) * 6579747667702517677785361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH5) = N3.frac (134013561122043939619089) (72377224344727694455638971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72377224344727694455638971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (651395019102549250100750739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72377224344727694455638971 + (134013561122043939619089 : Int) * 9) * (651395019102549250100750739 : Int) = (73583346394826089912210772 : Int) * 9 * 72377224344727694455638971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH5)) = N3.frac (73583346394826089912210772) (651395019102549250100750739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (651395019102549250100750739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (651395019102549250100750739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73583346394826089912210772 : Int) * 651395019102549250100750739 = (73583346394826089912210772 : Int) * 651395019102549250100750739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH5)) = q11EdgeS002G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 4 1 q11EdgeS002G025082P08LogH5 q11EdgeS002G025082P08LogH4 q11EdgeS002G025082P08LogH5_exact hBridge32
theorem q11EdgeS002G025082P08LogH3_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 3 3 = q11EdgeS002G025082P08LogH3 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH3 = N3.frac (483893669080063142514271490776840461740232215835415) (3333567111539027516411912855786701293120758114324717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH4 = N3.frac (73583346394826089912210772) (651395019102549250100750739) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (651395019102549250100750739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (476223873077003930915987550826671613302965444903531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (73583346394826089912210772 : Int) * (476223873077003930915987550826671613302965444903531 : Int) = (1095685143294173085469134278595549776752395847412 : Int) * 6579747667702517677785361 * 651395019102549250100750739 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH4) = N3.frac (1095685143294173085469134278595549776752395847412) (476223873077003930915987550826671613302965444903531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (476223873077003930915987550826671613302965444903531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3333567111539027516411912855786701293120758114324717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 476223873077003930915987550826671613302965444903531 + (1095685143294173085469134278595549776752395847412 : Int) * 7) * (3333567111539027516411912855786701293120758114324717 : Int) = (483893669080063142514271490776840461740232215835415 : Int) * 7 * 476223873077003930915987550826671613302965444903531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH4)) = N3.frac (483893669080063142514271490776840461740232215835415) (3333567111539027516411912855786701293120758114324717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3333567111539027516411912855786701293120758114324717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3333567111539027516411912855786701293120758114324717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (483893669080063142514271490776840461740232215835415 : Int) * 3333567111539027516411912855786701293120758114324717 = (483893669080063142514271490776840461740232215835415 : Int) * 3333567111539027516411912855786701293120758114324717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH4)) = q11EdgeS002G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 3 2 q11EdgeS002G025082P08LogH4 q11EdgeS002G025082P08LogH3 q11EdgeS002G025082P08LogH4_exact hBridge32
theorem q11EdgeS002G025082P08LogH2_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 2 4 = q11EdgeS002G025082P08LogH2 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH2 = N3.frac (22258271996267890634322412308714285436390268939718589911787980546791664252512) (109670152136393674532500694649120169334638385221344832732030756619732915339185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH3 = N3.frac (483893669080063142514271490776840461740232215835415) (3333567111539027516411912855786701293120758114324717) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3333567111539027516411912855786701293120758114324717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21934030427278734906500138929824033866927677044268966546406151323946583067837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (483893669080063142514271490776840461740232215835415 : Int) * (21934030427278734906500138929824033866927677044268966546406151323946583067837 : Int) = (64848313797831145564454675778050313892518379089924673076365844569016236935 : Int) * 6579747667702517677785361 * 3333567111539027516411912855786701293120758114324717 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH3) = N3.frac (64848313797831145564454675778050313892518379089924673076365844569016236935) (21934030427278734906500138929824033866927677044268966546406151323946583067837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21934030427278734906500138929824033866927677044268966546406151323946583067837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109670152136393674532500694649120169334638385221344832732030756619732915339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21934030427278734906500138929824033866927677044268966546406151323946583067837 + (64848313797831145564454675778050313892518379089924673076365844569016236935 : Int) * 5) * (109670152136393674532500694649120169334638385221344832732030756619732915339185 : Int) = (22258271996267890634322412308714285436390268939718589911787980546791664252512 : Int) * 5 * 21934030427278734906500138929824033866927677044268966546406151323946583067837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH3)) = N3.frac (22258271996267890634322412308714285436390268939718589911787980546791664252512) (109670152136393674532500694649120169334638385221344832732030756619732915339185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109670152136393674532500694649120169334638385221344832732030756619732915339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109670152136393674532500694649120169334638385221344832732030756619732915339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22258271996267890634322412308714285436390268939718589911787980546791664252512 : Int) * 109670152136393674532500694649120169334638385221344832732030756619732915339185 = (22258271996267890634322412308714285436390268939718589911787980546791664252512 : Int) * 109670152136393674532500694649120169334638385221344832732030756619732915339185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH3)) = q11EdgeS002G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 2 3 q11EdgeS002G025082P08LogH3 q11EdgeS002G025082P08LogH2 q11EdgeS002G025082P08LogH3_exact hBridge32
theorem q11EdgeS002G025082P08LogH1_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 1 5 = q11EdgeS002G025082P08LogH1 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH1 = N3.frac (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489) (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH2 = N3.frac (22258271996267890634322412308714285436390268939718589911787980546791664252512) (109670152136393674532500694649120169334638385221344832732030756619732915339185) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109670152136393674532500694649120169334638385221344832732030756619732915339185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (22258271996267890634322412308714285436390268939718589911787980546791664252512 : Int) * (721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785 : Int) = (2982910294642925937401873319732440661950702260376403191179408622055987840280273921706759755191401568 : Int) * 6579747667702517677785361 * 109670152136393674532500694649120169334638385221344832732030756619732915339185 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH2) = N3.frac (2982910294642925937401873319732440661950702260376403191179408622055987840280273921706759755191401568) (721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785 + (2982910294642925937401873319732440661950702260376403191179408622055987840280273921706759755191401568 : Int) * 3) * (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 : Int) = (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489 : Int) * 3 * 721601927736016566400005293035484539412537366953935401100635846603612865678418564525546975396942670785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH2)) = N3.frac (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489) (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489 : Int) * 2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 = (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489 : Int) * 2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH2)) = q11EdgeS002G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 1 4 q11EdgeS002G025082P08LogH2 q11EdgeS002G025082P08LogH1 q11EdgeS002G025082P08LogH2_exact hBridge32
theorem q11EdgeS002G025082P08LogH0_exact : hsum (q11EdgeS002G025082P08LogY ^ 2) 0 6 = q11EdgeS002G025082P08LogH0 := by
  have hBridge1 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt2 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge6 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge8 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P08LogH0 = N3.frac (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892) (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P08LogH1 = N3.frac (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489) (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355) := rfl
  have hInt19 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (134013561122043939619089 : Int) * (730550658619945344212210912994681861398389473735064610674174072469780829199259386290667254662516875489 : Int) * (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) = (32634565113904500557515811533403635077252438457342692521185515532297485981357597377631625005731221534502360496471007033536507 : Int) * 6579747667702517677785361 * 2164805783208049699200015879106453618237612100861806203301907539810838597035255693576640926190828012355 := rfl
  have hBridge23 : ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH1) = N3.frac (32634565113904500557515811533403635077252438457342692521185515532297485981357597377631625005731221534502360496471007033536507) (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 + (32634565113904500557515811533403635077252438457342692521185515532297485981357597377631625005731221534502360496471007033536507 : Int) * 1) * (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) = (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892 : Int) * 1 * 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH1)) = N3.frac (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892) (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892 : Int) * 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 = (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892 : Int) * 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P08LogY ^ 2) * q11EdgeS002G025082P08LogH1)) = q11EdgeS002G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 0 5 q11EdgeS002G025082P08LogH1 q11EdgeS002G025082P08LogH0 q11EdgeS002G025082P08LogH1_exact hBridge32
theorem q11EdgeS002G025082P08LogP0_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P08LogP0 := by
  have hBridge1 : q11EdgeS002G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P08LogP1_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P08LogP1 := by
  have hBridge1 : q11EdgeS002G025082P08LogP1 = N3.frac (134013561122043939619089) (6579747667702517677785361) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (134013561122043939619089 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 1 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP0 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134013561122043939619089 : Int) * 6579747667702517677785361 = (134013561122043939619089 : Int) * 6579747667702517677785361 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP0 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 0 q11EdgeS002G025082P08LogP0 q11EdgeS002G025082P08LogP1 q11EdgeS002G025082P08LogP0_exact hBridge19
theorem q11EdgeS002G025082P08LogP2_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P08LogP2 := by
  have hBridge1 : q11EdgeS002G025082P08LogP2 = N3.frac (17959634564611806908540924129605841686413189921) (43293079370636720992362504620606510300269585900321) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP1 = N3.frac (134013561122043939619089) (6579747667702517677785361) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43293079370636720992362504620606510300269585900321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134013561122043939619089 : Int) * (134013561122043939619089 : Int) * (43293079370636720992362504620606510300269585900321 : Int) = (17959634564611806908540924129605841686413189921 : Int) * 6579747667702517677785361 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP1 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (17959634564611806908540924129605841686413189921) (43293079370636720992362504620606510300269585900321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43293079370636720992362504620606510300269585900321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43293079370636720992362504620606510300269585900321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17959634564611806908540924129605841686413189921 : Int) * 43293079370636720992362504620606510300269585900321 = (17959634564611806908540924129605841686413189921 : Int) * 43293079370636720992362504620606510300269585900321 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP1 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 1 q11EdgeS002G025082P08LogP1 q11EdgeS002G025082P08LogP2 q11EdgeS002G025082P08LogP1_exact hBridge19
theorem q11EdgeS002G025082P08LogP3_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P08LogP3 := by
  have hBridge1 : q11EdgeS002G025082P08LogP3 = N3.frac (2406834584454177382842357680836010421477412513976338084313794154001969) (284857538016606946837664141945766673596463338237259305797482484726579000881) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP2 = N3.frac (17959634564611806908540924129605841686413189921) (43293079370636720992362504620606510300269585900321) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (43293079370636720992362504620606510300269585900321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (284857538016606946837664141945766673596463338237259305797482484726579000881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17959634564611806908540924129605841686413189921 : Int) * (134013561122043939619089 : Int) * (284857538016606946837664141945766673596463338237259305797482484726579000881 : Int) = (2406834584454177382842357680836010421477412513976338084313794154001969 : Int) * 43293079370636720992362504620606510300269585900321 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP2 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (2406834584454177382842357680836010421477412513976338084313794154001969) (284857538016606946837664141945766673596463338237259305797482484726579000881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (284857538016606946837664141945766673596463338237259305797482484726579000881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (284857538016606946837664141945766673596463338237259305797482484726579000881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2406834584454177382842357680836010421477412513976338084313794154001969 : Int) * 284857538016606946837664141945766673596463338237259305797482484726579000881 = (2406834584454177382842357680836010421477412513976338084313794154001969 : Int) * 284857538016606946837664141945766673596463338237259305797482484726579000881 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP2 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 2 q11EdgeS002G025082P08LogP2 q11EdgeS002G025082P08LogP3 q11EdgeS002G025082P08LogP2_exact hBridge19
theorem q11EdgeS002G025082P08LogP4_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P08LogP4 := by
  have hBridge1 : q11EdgeS002G025082P08LogP4 = N3.frac (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241) (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP3 = N3.frac (2406834584454177382842357680836010421477412513976338084313794154001969) (284857538016606946837664141945766673596463338237259305797482484726579000881) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (284857538016606946837664141945766673596463338237259305797482484726579000881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2406834584454177382842357680836010421477412513976338084313794154001969 : Int) * (134013561122043939619089 : Int) * (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 : Int) = (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241 : Int) * 284857538016606946837664141945766673596463338237259305797482484726579000881 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP3 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241) (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241 : Int) * 1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 = (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241 : Int) * 1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP3 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 3 q11EdgeS002G025082P08LogP3 q11EdgeS002G025082P08LogP4 q11EdgeS002G025082P08LogP3_exact hBridge19
theorem q11EdgeS002G025082P08LogP5_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P08LogP5 := by
  have hBridge1 : q11EdgeS002G025082P08LogP5 = N3.frac (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449) (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP4 = N3.frac (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241) (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322548473694399127098625443306479782797922831217169814974404484469252985570924419522815986241 : Int) * (134013561122043939619089 : Int) * (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 : Int) = (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449 : Int) * 1874290721392250821818195566325933868603993160919312730131521679489903547216671596170251884147903041 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP4 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449) (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449 : Int) * 12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 = (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449 : Int) * 12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP4 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 4 q11EdgeS002G025082P08LogP4 q11EdgeS002G025082P08LogP5 q11EdgeS002G025082P08LogP4_exact hBridge19
theorem q11EdgeS002G025082P08LogP6_exact : (q11EdgeS002G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P08LogP6 := by
  have hBridge1 : q11EdgeS002G025082P08LogP6 = N3.frac (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961) (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161) := rfl
  have hBridge2 : q11EdgeS002G025082P08LogP5 = N3.frac (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449) (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801) := rfl
  have hBridge3 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hInt4 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge8 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge10 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge9.trans hBridge8
  have hInt11 : (12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43225869594266339225566957602974721850361086002303096838789885124877738652822256154281632677854405491982069404954449 : Int) * (134013561122043939619089 : Int) * (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 : Int) = (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961 : Int) * 12332360002677131701824238064071206296804362921835405768639903810244891494653126861076967054683559188558278505770837037182801 * 6579747667702517677785361 := rfl
  have hBridge15 : (q11EdgeS002G025082P08LogP5 * (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961) (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961 : Int) * 81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 = (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961 : Int) * 81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 := rfl
  have hBridge19 : (q11EdgeS002G025082P08LogP5 * (q11EdgeS002G025082P08LogY ^ 2)) = q11EdgeS002G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08LogY ^ 2) 5 q11EdgeS002G025082P08LogP5 q11EdgeS002G025082P08LogP6 q11EdgeS002G025082P08LogP5_exact hBridge19
def q11EdgeS002G025082P08LogPositive : QI := ⟨((315990800753 : Rat) / 1099511627776), ((315990800801 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P08LogPositive_exact : logPos q11EdgeS002G025082P08LogArgument q11EdgeS002G025082P08LogK = q11EdgeS002G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P08LogArgument q11EdgeS002G025082P08LogK q11EdgeS002G025082P08LogDown q11EdgeS002G025082P08LogUp q11EdgeS002G025082P08LogY q11EdgeS002G025082P08LogH0 q11EdgeS002G025082P08LogP6 q11EdgeS002G025082P08LogPositive
    q11EdgeS002G025082P08LogDown_exact q11EdgeS002G025082P08LogUp_exact q11EdgeS002G025082P08LogY_exact q11EdgeS002G025082P08LogH0_exact q11EdgeS002G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08LogDown = N3.frac (1465590254743) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P08LogUp = N3.frac (183198781843) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G025082P08LogY = N3.frac (366078626967) (2565101882519) := rfl
  have hBridge7 : q11EdgeS002G025082P08LogH0 = N3.frac (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892) (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385) := rfl
  have hBridge8 : q11EdgeS002G025082P08LogP6 = N3.frac (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961) (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1465590254743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465590254742 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2565101882519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565101882518 rfl
  have hInt15 : (0 : Int) * 2565101882519 ≤ (366078626967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366078626967 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366078626967 : Int) * (4780593166144600205759847466200818059346932163363973913447548482476580711422811438892263941058901509129439585218243266348914892 : Int) * (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) = (1750072982350038552305710645366149415057902447067974510107684245837191126570618864552621606981006880535389458834872483984804038813699092564 : Int) * 2565101882519 * 4747958601030695705202331654667414424269679724906631220926362966944283225441453841514632316053170287594937224721772259315378385 := rfl
  have hBridge21 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0) = N3.frac (1750072982350038552305710645366149415057902447067974510107684245837191126570618864552621606981006880535389458834872483984804038813699092564) (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1750072982350038552305710645366149415057902447067974510107684245837191126570618864552621606981006880535389458834872483984804038813699092564 : Int) * (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) = (3500145964700077104611421290732298830115804894135949020215368491674382253141237729105243213962013761070778917669744967969608077627398185128 : Int) * 1 * 12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) = N3.frac (3500145964700077104611421290732298830115804894135949020215368491674382253141237729105243213962013761070778917669744967969608077627398185128) (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (208142157651397710809921250458976624617088740744683292056506993563097198608880216823721425440329622169382677910358039417782797977103218188200875805600188999829559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366078626967 : Int) * (5792852716924712720797466467753821367081453658511345292351102818549982939319230557967862944825834627173005476752027462460603437378455876961 : Int) * (208142157651397710809921250458976624617088740744683292056506993563097198608880216823721425440329622169382677910358039417782797977103218188200875805600188999829559 : Int) = (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 2565101882519 * 81143816964882671980023576974376251370816882930823614675984061964156116294753547908684717917852376972376839986153212554919204827553181329232198776161 := rfl
  have hBridge31 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) = N3.frac (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287) (208142157651397710809921250458976624617088740744683292056506993563097198608880216823721425440329622169382677910358039417782797977103218188200875805600188999829559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2565101882519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (366078626967 : Int) * (366078626967 : Int) * (6579747667702517677785361 : Int) = (134013561122043939619089 : Int) * 2565101882519 * 2565101882519 := rfl
  have hBridge36 : (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) = N3.frac (134013561122043939619089) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082P08LogY ^ 2) = (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogY) := pow_two q11EdgeS002G025082P08LogY
  have hBridge38 : (q11EdgeS002G025082P08LogY ^ 2) = N3.frac (134013561122043939619089) (6579747667702517677785361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6579747667702517677785361 - (134013561122043939619089 : Int) * 1) * (6579747667702517677785361 : Int) = (6445734106580473738166272 : Int) * 1 * 6579747667702517677785361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2)) = N3.frac (6445734106580473738166272) (6579747667702517677785361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (208142157651397710809921250458976624617088740744683292056506993563097198608880216823721425440329622169382677910358039417782797977103218188200875805600188999829559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6579747667702517677785361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (203902804841044493888929918351506547529319979759942778954334862877697060538133067025017864615945755085398491826808604760104306933530760317886235298059637456109568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6445734106580473738166272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 6579747667702517677785361 * (203902804841044493888929918351506547529319979759942778954334862877697060538133067025017864615945755085398491826808604760104306933530760317886235298059637456109568 : Int) = (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 208142157651397710809921250458976624617088740744683292056506993563097198608880216823721425440329622169382677910358039417782797977103218188200875805600188999829559 * (6445734106580473738166272 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))) = N3.frac (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287) (203902804841044493888929918351506547529319979759942778954334862877697060538133067025017864615945755085398491826808604760104306933530760317886235298059637456109568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203902804841044493888929918351506547529319979759942778954334862877697060538133067025017864615945755085398491826808604760104306933530760317886235298059637456109568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * (101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 : Int) = (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 1 * 203902804841044493888929918351506547529319979759942778954334862877697060538133067025017864615945755085398491826808604760104306933530760317886235298059637456109568 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2)))) = N3.frac (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287) (101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G025082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G025082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((183198781843 : Int) * 1099511627776 - (1465590254743 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1465590254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1465590254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1465590254743 : Int) = (1 : Int) * 1099511627776 * (1465590254743 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) / q11EdgeS002G025082P08LogDown) = N3.frac (1) (1465590254743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3500145964700077104611421290732298830115804894135949020215368491674382253141237729105243213962013761070778917669744967969608077627398185128 : Int) * 101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 - (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815) * (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) = (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913 : Int) * 12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 * 101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) = N3.frac (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913) (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913 : Int) * 1 + (0 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) * (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) = (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogK : Rat) * L2.lo)) = N3.frac (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913) (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3500145964700077104611421290732298830115804894135949020215368491674382253141237729105243213962013761070778917669744967969608077627398185128 : Int) * 101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 + (2120639568833854355540455349807542306628565447358272177815930927103021492287258800359784568553078817265298193696153452191054841685785693384474768607287 : Int) * 12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815) * (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) = (11280505112155097167141341010109245439437631805990395212802078724180617289160914254889141858245846704731288178236003333250865089432960388274859614746487245664606903 : Int) * 12178997545626115207118749189175568952540490024091205796304713033584667070564986523689427628192100088807850108067447368375868929490301951815 * 101951402420522246944464959175753273764659989879971389477167431438848530269066533512508932307972877542699245913404302380052153466765380158943117649029818728054784 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) = N3.frac (11280505112155097167141341010109245439437631805990395212802078724180617289160914254889141858245846704731288178236003333250865089432960388274859614746487245664606903) (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1465590254743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11280505112155097167141341010109245439437631805990395212802078724180617289160914254889141858245846704731288178236003333250865089432960388274859614746487245664606903 : Int) * 1465590254743 + (1 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) * (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) = (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 * 1465590254743 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) / q11EdgeS002G025082P08LogDown)) = N3.frac (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783) (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783 : Int) * 1 + (0 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) * (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Int) = (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) / q11EdgeS002G025082P08LogDown)) + ((q11EdgeS002G025082P08LogK : Rat) * L2.hi)) = N3.frac (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783) (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315990800753 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 ≤ (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36171681956466935388440767210465685168098340539428763361227862887856265550492789308223731682822429818246095450185860104768928294618987977049390852101598240695123968 rfl
  have hInt114 : (11280505110522204699139273156343094820085824229886399818336209147262350475291587705827952581968812586945417488941723724104826931245848160176804630840441673836995913 : Int) * 1099511627776 < ((315990800753 : Int)+1) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3079607975434129685178242072199325231295755564360221587481598216100418603097826094092207255747128035693114226474796311551150790085683384143709442774881969605967871 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogK : Rat) * L2.lo))) = N3.frac (315990800753) 1099511627776 := root129_rdn_cert (315990800753 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315990800801 : Int)-1) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 < (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16192319813101714166312551992586638201207647181184039091976919988408012272245935860624260403590057978890545906980795839454899045683450483319993436903084676620484607 rfl
  have hInt118 : (11280505112181879065973483567630194326045470825947312655755953146460980491787428735383285725823153237044398663989341400114081602564160706578984223684578966799833783 : Int) * 1099511627776 ≤ (315990800801 : Int) * 39251289931901065073619009282665010399394096103788984948709461103956684153590615402315938938569557853939209676660656416320079084704671361193100294876480210301091840 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23058970118799350907306457290078372198186448922604945856732541115548671881344679541691678534979499875048663769679860576865180039021220877873106857973395533680607232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) / q11EdgeS002G025082P08LogDown)) + ((q11EdgeS002G025082P08LogK : Rat) * L2.hi))) = N3.frac (315990800801) 1099511627776 := root129_rup_cert (315990800801 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082P08LogPositive.lo = N3.frac (315990800753) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G025082P08LogPositive.hi = N3.frac (315990800801) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315990800753 : Int) * 1099511627776 = (315990800753 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogK : Rat) * L2.lo))) = q11EdgeS002G025082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315990800801 : Int) * 1099511627776 = (315990800801 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P08LogY * q11EdgeS002G025082P08LogP6) / ((1 : Rat) - (q11EdgeS002G025082P08LogY ^ 2))))) + ((q11EdgeS002G025082P08LogUp - q11EdgeS002G025082P08LogDown) / q11EdgeS002G025082P08LogDown)) + ((q11EdgeS002G025082P08LogK : Rat) * L2.hi))) = q11EdgeS002G025082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082P08LogValue : QI := ⟨((315990800753 : Rat) / 1099511627776), ((315990800801 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P08LogValue_exact : logI q11EdgeS002G025082P08LogArgument = q11EdgeS002G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P08LogArgument q11EdgeS002G025082P08LogK q11EdgeS002G025082P08LogPositive q11EdgeS002G025082P08LogValue q11EdgeS002G025082P08LogK_exact q11EdgeS002G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08LogArgument = N3.frac (33763400114045294110390000469234270028024001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (33763400114045294110390000469234270028024001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33763400114045294110390000469234270028024000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P08LogPositive.lo = N3.frac (315990800753) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082P08LogPositive.hi = N3.frac (315990800801) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G025082P08LogValue.lo = N3.frac (315990800753) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082P08LogValue.hi = N3.frac (315990800801) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315990800753 : Int) * 1099511627776 = (315990800753 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082P08LogPositive.lo = q11EdgeS002G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315990800801 : Int) * 1099511627776 = (315990800801 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G025082P08LogPositive.hi = q11EdgeS002G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P08AtanMagnitude : Rat := ((5735959133447641230751 : Rat) / 928532677650000000000)
def q11EdgeS002G025082P08AtanReduced : Rat := ((928532677650000000000 : Rat) / 5735959133447641230751)
def q11EdgeS002G025082P08AtanRatio : Rat := ((-2021828422847641230751 : Rat) / 23872369211440564923004)
def q11EdgeS002G025082P08AtanDown : Rat := ((-93121208063 : Rat) / 1099511627776)
def q11EdgeS002G025082P08AtanUp : Rat := ((-46560604031 : Rat) / 549755813888)
def q11EdgeS002G025082P08AtanIndex : Nat := 1
theorem q11EdgeS002G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P08AtanArgument = q11EdgeS002G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P08AtanArgument = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (5735959133447641230751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735959133447641230751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P08AtanMagnitude = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5735959133447641230751 : Int) * 928532677650000000000 = (5735959133447641230751 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P08AtanArgument = q11EdgeS002G025082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P08AtanMagnitude = q11EdgeS002G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P08AtanMagnitude = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (5735959133447641230751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4807426455797641230750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (5735959133447641230751 : Int) = (928532677650000000000 : Int) * 1 * (5735959133447641230751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P08AtanMagnitude) = N3.frac (928532677650000000000) (5735959133447641230751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P08AtanReduced = N3.frac (928532677650000000000) (5735959133447641230751) := rfl
  have hInt14 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 5735959133447641230751 = (928532677650000000000 : Int) * 5735959133447641230751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P08AtanMagnitude) = q11EdgeS002G025082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P08AtanIndex_exact : atIdx q11EdgeS002G025082P08AtanReduced = q11EdgeS002G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P08AtanReduced = N3.frac (928532677650000000000) (5735959133447641230751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5735959133447641230751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5735959133447641230750 rfl
  have hInt12 : (1 : Int) * 5735959133447641230751 ≤ (928532677650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1692302287752358769249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G025082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5735959133447641230751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5735959133447641230750 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (928532677650000000000 : Int) * 8 < (3 : Int) * 5735959133447641230751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9779615979142923692252 rfl
  have hBridge25 : q11EdgeS002G025082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G025082P08AtanIndex]
theorem q11EdgeS002G025082P08AtanRatio_exact : (q11EdgeS002G025082P08AtanReduced - (q11EdgeS002G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P08AtanReduced * ((q11EdgeS002G025082P08AtanIndex : Rat) / 4)) = q11EdgeS002G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P08AtanReduced = N3.frac (928532677650000000000) (5735959133447641230751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G025082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G025082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22943836533790564923004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 4 - (1 : Int) * 5735959133447641230751) * (22943836533790564923004 : Int) = (-2021828422847641230751 : Int) * 5735959133447641230751 * 4 := rfl
  have hBridge16 : (q11EdgeS002G025082P08AtanReduced - ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2021828422847641230751) (22943836533790564923004) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (1 : Int) * (5735959133447641230751 : Int) = (232133169412500000000 : Int) * 5735959133447641230751 * 4 := rfl
  have hBridge22 : (q11EdgeS002G025082P08AtanReduced * ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (232133169412500000000) (5735959133447641230751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5735959133447641230751 + (232133169412500000000 : Int) * 1) * (5735959133447641230751 : Int) = (5968092302860141230751 : Int) * 1 * 5735959133447641230751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P08AtanReduced * ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5968092302860141230751) (5735959133447641230751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22943836533790564923004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5735959133447641230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23872369211440564923004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5968092302860141230751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2021828422847641230751 : Int) * 5735959133447641230751 * (23872369211440564923004 : Int) = (-2021828422847641230751 : Int) * 22943836533790564923004 * (5968092302860141230751 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P08AtanReduced - ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P08AtanReduced * ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2021828422847641230751) (23872369211440564923004) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P08AtanRatio = N3.frac (-2021828422847641230751) (23872369211440564923004) := rfl
  have hInt35 : (23872369211440564923004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23872369211440564923004 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2021828422847641230751 : Int) * 23872369211440564923004 = (-2021828422847641230751 : Int) * 23872369211440564923004 := rfl
  have hBridge38 : ((q11EdgeS002G025082P08AtanReduced - ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P08AtanReduced * ((q11EdgeS002G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P08AtanDown_exact : rdn q11EdgeS002G025082P08AtanRatio = q11EdgeS002G025082P08AtanDown := by
  have hBridge1 : q11EdgeS002G025082P08AtanRatio = N3.frac (-2021828422847641230751) (23872369211440564923004) := rfl
  have hInt2 : 0 < (23872369211440564923004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-93121208063 : Int) * 23872369211440564923004 ≤ (-2021828422847641230751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6319247288231022041476 rfl
  have hInt4 : (-2021828422847641230751 : Int) * 1099511627776 < ((-93121208063 : Int)+1) * 23872369211440564923004 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17553121923209542881527 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P08AtanRatio) = N3.frac (-93121208063) 1099511627776 := root129_rdn_cert (-93121208063 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93121208063 : Int) * 1099511627776 = (-93121208063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P08AtanRatio) = q11EdgeS002G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P08AtanUp_exact : rup q11EdgeS002G025082P08AtanRatio = q11EdgeS002G025082P08AtanUp := by
  have hBridge1 : q11EdgeS002G025082P08AtanRatio = N3.frac (-2021828422847641230751) (23872369211440564923004) := rfl
  have hInt2 : 0 < (23872369211440564923004 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-93121208062 : Int)-1) * 23872369211440564923004 < (-2021828422847641230751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6319247288231022041475 rfl
  have hInt4 : (-2021828422847641230751 : Int) * 1099511627776 ≤ (-93121208062 : Int) * 23872369211440564923004 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17553121923209542881528 rfl
  have hBridge5 : (rup q11EdgeS002G025082P08AtanRatio) = N3.frac (-93121208062) 1099511627776 := root129_rup_cert (-93121208062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P08AtanUp = N3.frac (-46560604031) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-93121208062 : Int) * 549755813888 = (-46560604031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P08AtanRatio) = q11EdgeS002G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P08AtanH0 : Rat := ((8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G025082P08AtanH1 : Rat := ((2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G025082P08AtanH2 : Rat := ((1218186427789401123383366742291951958138461207619576581323342346492185763013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G025082P08AtanH3 : Rat := ((143886187492716325567814304960046407077650884361279 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G025082P08AtanH4 : Rat := ((13220139981240908095860215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P08AtanP1 : Rat := ((8671559391112536211969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082P08AtanP2 : Rat := ((75195942273592019772467361500762331698856961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082P08AtanP3 : Rat := ((652066079396123036859506671191068677246264003840424005838107166209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082P08AtanP4 : Rat := ((5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082P08AtanP5 : Rat := ((49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082P08AtanP6 : Rat := ((425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082P08AtanH6_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 6 0 = q11EdgeS002G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P08AtanH5_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 5 1 = q11EdgeS002G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8671559391112536211969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH6)) = q11EdgeS002G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 5 0 q11EdgeS002G025082P08AtanH6 q11EdgeS002G025082P08AtanH5 q11EdgeS002G025082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3602a849d5025af4 : q11EdgeS002G025082P08AtanH4 = N3.frac (13220139981240908095860215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanH4_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 4 2 = q11EdgeS002G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH4 = N3.frac (13220139981240908095860215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3602a849d5025af4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8671559391112536211969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8671559391112536211969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH5) = N3.frac (-8671559391112536211969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8671559391112536211969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220139981240908095860215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH5)) = N3.frac (13220139981240908095860215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220139981240908095860215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220139981240908095860215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH5)) = q11EdgeS002G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 4 1 q11EdgeS002G025082P08AtanH5 q11EdgeS002G025082P08AtanH4 q11EdgeS002G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a19df7f97099d395 : q11EdgeS002G025082P08AtanH3 = N3.frac (143886187492716325567814304960046407077650884361279) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanH3_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 3 3 = q11EdgeS002G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH3 = N3.frac (143886187492716325567814304960046407077650884361279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a19df7f97099d395
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH4 = N3.frac (13220139981240908095860215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3602a849d5025af4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8671559391112536211969 : Int) * (13220139981240908095860215 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114639229006151904907213354123658838326633913335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH4) = N3.frac (-114639229006151904907213354123658838326633913335) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114639229006151904907213354123658838326633913335 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143886187492716325567814304960046407077650884361279 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH4)) = N3.frac (143886187492716325567814304960046407077650884361279) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143886187492716325567814304960046407077650884361279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143886187492716325567814304960046407077650884361279 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH4)) = q11EdgeS002G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 3 2 q11EdgeS002G025082P08AtanH4 q11EdgeS002G025082P08AtanH3 q11EdgeS002G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9b81708b74f12ab9 : q11EdgeS002G025082P08AtanH2 = N3.frac (1218186427789401123383366742291951958138461207619576581323342346492185763013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanH2_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 2 4 = q11EdgeS002G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH2 = N3.frac (1218186427789401123383366742291951958138461207619576581323342346492185763013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b81708b74f12ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH3 = N3.frac (143886187492716325567814304960046407077650884361279) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a19df7f97099d395
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8671559391112536211969 : Int) * (143886187492716325567814304960046407077650884361279 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1247717620403843403571685144578114665997026583045471330986150200719948351 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH3) = N3.frac (-1247717620403843403571685144578114665997026583045471330986150200719948351) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1247717620403843403571685144578114665997026583045471330986150200719948351 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218186427789401123383366742291951958138461207619576581323342346492185763013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH3)) = N3.frac (1218186427789401123383366742291951958138461207619576581323342346492185763013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218186427789401123383366742291951958138461207619576581323342346492185763013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218186427789401123383366742291951958138461207619576581323342346492185763013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH3)) = q11EdgeS002G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 2 3 q11EdgeS002G025082P08AtanH3 q11EdgeS002G025082P08AtanH2 q11EdgeS002G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5a5870a11a640b6a : q11EdgeS002G025082P08AtanH1 = N3.frac (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanH1_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 1 5 = q11EdgeS002G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH1 = N3.frac (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5870a11a640b6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH2 = N3.frac (1218186427789401123383366742291951958138461207619576581323342346492185763013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b81708b74f12ab9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8671559391112536211969 : Int) * (1218186427789401123383366742291951958138461207619576581323342346492185763013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10563575958023014767796450524231490148475844265666574544330264920302121382204279065711554968102597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH2) = N3.frac (-10563575958023014767796450524231490148475844265666574544330264920302121382204279065711554968102597) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10563575958023014767796450524231490148475844265666574544330264920302121382204279065711554968102597 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH2)) = N3.frac (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH2)) = q11EdgeS002G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 1 4 q11EdgeS002G025082P08AtanH2 q11EdgeS002G025082P08AtanH1 q11EdgeS002G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28e658a6a5e4902e : q11EdgeS002G025082P08AtanH0 = N3.frac (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanH0_exact : hsum (-q11EdgeS002G025082P08AtanDown ^ 2) 0 6 = q11EdgeS002G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge8 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (-8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P08AtanH0 = N3.frac (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28e658a6a5e4902e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P08AtanH1 = N3.frac (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5a5870a11a640b6a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8671559391112536211969 : Int) * (2456501450530628130398453620101601202217647879056267374744502792114361661894435556210809655443642683 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21301698222630435665224553796079220828248903683770678025462688793547200138601953643776234153231144068851203680707583872827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH1) = N3.frac (-21301698222630435665224553796079220828248903683770678025462688793547200138601953643776234153231144068851203680707583872827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21301698222630435665224553796079220828248903683770678025462688793547200138601953643776234153231144068851203680707583872827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH1)) = N3.frac (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P08AtanDown ^ 2)) * q11EdgeS002G025082P08AtanH1)) = q11EdgeS002G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P08AtanDown ^ 2) 0 5 q11EdgeS002G025082P08AtanH1 q11EdgeS002G025082P08AtanH0 q11EdgeS002G025082P08AtanH1_exact hBridge33
theorem q11EdgeS002G025082P08AtanP0_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c6be95397780f8d6 : q11EdgeS002G025082P08AtanP1 = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP1_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP1 = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6be95397780f8d6
  have hBridge2 : q11EdgeS002G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP0 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8671559391112536211969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8671559391112536211969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP0 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 0 q11EdgeS002G025082P08AtanP0 q11EdgeS002G025082P08AtanP1 q11EdgeS002G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b39b64572a85b873 : q11EdgeS002G025082P08AtanP2 = N3.frac (75195942273592019772467361500762331698856961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP2_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP2 = N3.frac (75195942273592019772467361500762331698856961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b39b64572a85b873
  have hBridge2 : q11EdgeS002G025082P08AtanP1 = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c6be95397780f8d6
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8671559391112536211969 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (75195942273592019772467361500762331698856961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP1 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (75195942273592019772467361500762331698856961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75195942273592019772467361500762331698856961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (75195942273592019772467361500762331698856961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP1 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 1 q11EdgeS002G025082P08AtanP1 q11EdgeS002G025082P08AtanP2 q11EdgeS002G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_718ae3fce1c26a12 : q11EdgeS002G025082P08AtanP3 = N3.frac (652066079396123036859506671191068677246264003840424005838107166209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP3_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP3 = N3.frac (652066079396123036859506671191068677246264003840424005838107166209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_718ae3fce1c26a12
  have hBridge2 : q11EdgeS002G025082P08AtanP2 = N3.frac (75195942273592019772467361500762331698856961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b39b64572a85b873
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75195942273592019772467361500762331698856961 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (652066079396123036859506671191068677246264003840424005838107166209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP2 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (652066079396123036859506671191068677246264003840424005838107166209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (652066079396123036859506671191068677246264003840424005838107166209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (652066079396123036859506671191068677246264003840424005838107166209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP2 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 2 q11EdgeS002G025082P08AtanP2 q11EdgeS002G025082P08AtanP3 q11EdgeS002G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d381e482b43653ca : q11EdgeS002G025082P08AtanP4 = N3.frac (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP4_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP4 = N3.frac (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d381e482b43653ca
  have hBridge2 : q11EdgeS002G025082P08AtanP3 = N3.frac (652066079396123036859506671191068677246264003840424005838107166209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_718ae3fce1c26a12
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (652066079396123036859506671191068677246264003840424005838107166209 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP3 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP3 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 3 q11EdgeS002G025082P08AtanP3 q11EdgeS002G025082P08AtanP4 q11EdgeS002G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_efd9f7d35dfcb1e5 : q11EdgeS002G025082P08AtanP5 = N3.frac (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP5_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP5 = N3.frac (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efd9f7d35dfcb1e5
  have hBridge2 : q11EdgeS002G025082P08AtanP4 = N3.frac (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d381e482b43653ca
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5654429734413383375799211107786886186322716332529910866396797608775885140273233938155521 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP4 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP4 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 4 q11EdgeS002G025082P08AtanP4 q11EdgeS002G025082P08AtanP5 q11EdgeS002G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5d344a631baa88c : q11EdgeS002G025082P08AtanP6 = N3.frac (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanP6_exact : (q11EdgeS002G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P08AtanP6 = N3.frac (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5d344a631baa88c
  have hBridge2 : q11EdgeS002G025082P08AtanP5 = N3.frac (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efd9f7d35dfcb1e5
  have hBridge3 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-93121208063 : Int) * (-93121208063 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8671559391112536211969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P08AtanDown ^ 2) = (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanDown) := pow_two q11EdgeS002G025082P08AtanDown
  have hBridge10 : (q11EdgeS002G025082P08AtanDown ^ 2) = N3.frac (8671559391112536211969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49032723264838338591650692097570286941663810900321318595733540976000377257437709407113807299089105348143630849 : Int) * (8671559391112536211969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P08AtanP5 * (q11EdgeS002G025082P08AtanDown ^ 2)) = N3.frac (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P08AtanP5 * (q11EdgeS002G025082P08AtanDown ^ 2)) = q11EdgeS002G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P08AtanDown ^ 2) 5 q11EdgeS002G025082P08AtanP5 q11EdgeS002G025082P08AtanP6 q11EdgeS002G025082P08AtanP5_exact hBridge19
def q11EdgeS002G025082P08AtanSeries : QI := ⟨((-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059 : Rat) / (3465 * 2 ^ 520)), ((-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G025082P08AtanShifted : QI := ⟨((182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973 : Rat) / (330448150634765625 * 2 ^ 520)), ((182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G025082P08AtanPositive : QI := ⟨((1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Rat) / (330448150634765625 * 2 ^ 520)), ((1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS002G025082P08AtanValue : QI := ⟨((1550651447805 : Rat) / 1099511627776), ((1550651447807 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a5f906b24e0e21e0 : q11EdgeS002G025082P08AtanSeries.lo = N3.frac (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e65f26dcb79236a0 : q11EdgeS002G025082P08AtanSeries.hi = N3.frac (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanSeries_exact : atser q11EdgeS002G025082P08AtanRatio = q11EdgeS002G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P08AtanRatio q11EdgeS002G025082P08AtanDown q11EdgeS002G025082P08AtanUp q11EdgeS002G025082P08AtanH0 q11EdgeS002G025082P08AtanP6 q11EdgeS002G025082P08AtanSeries
    q11EdgeS002G025082P08AtanDown_exact q11EdgeS002G025082P08AtanUp_exact q11EdgeS002G025082P08AtanH0_exact q11EdgeS002G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08AtanDown = N3.frac (-93121208063) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P08AtanUp = N3.frac (-46560604031) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G025082P08AtanH0 = N3.frac (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28e658a6a5e4902e
  have hBridge7 : q11EdgeS002G025082P08AtanP6 = N3.frac (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5d344a631baa88c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-93121208063 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93121208062 rfl
  have hBridge11 : q11EdgeS002G025082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-93121208063 : Int) * (8926194129348507827492535377194356923724181668469488793932771981619796810149752785747944914962446441856553287204862480675013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-831217980729791532042516498439103896283604141973957752747060591734753910517738839349648239500880816943618130657850594768240202258229819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) = N3.frac (-831217980729791532042516498439103896283604141973957752747060591734753910517738839349648239500880816943618130657850594768240202258229819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G025082P08AtanDown) = N3.frac (93121208063) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-93121208063) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (93121208063 : Int) * (425190171899031032050015438246602905231047211618672726547351012423818428212594919203653754837833261962200137445560516140880351431681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (39594222463752404563623109047324037040960618480518413984719377249412093790518680668300115574065064011284022640315238159212589025658126330843903 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) = N3.frac (39594222463752404563623109047324037040960618480518413984719377249412093790518680668300115574065064011284022640315238159212589025658126330843903) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (39594222463752404563623109047324037040960618480518413984719377249412093790518680668300115574065064011284022640315238159212589025658126330843903 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3045709420288646504894085311332618233920047575424493383439952096108622599270667743715393505697312616252617126178095243016353001973702025449531 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat)) = N3.frac (3045709420288646504894085311332618233920047575424493383439952096108622599270667743715393505697312616252617126178095243016353001973702025449531) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-831217980729791532042516498439103896283604141973957752747060591734753910517738839349648239500880816943618130657850594768240202258229819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (3045709420288646504894085311332618233920047575424493383439952096108622599270667743715393505697312616252617126178095243016353001973702025449531 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) - (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat))) = N3.frac (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-831217980729791532042516498439103896283604141973957752747060591734753910517738839349648239500880816943618130657850594768240202258229819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (3045709420288646504894085311332618233920047575424493383439952096108622599270667743715393505697312616252617126178095243016353001973702025449531 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1004880878632169713687508575827694154683798273960184536532693701480412055031888407555245765127746256258013128208850951745124959316989580320270443546529024037229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) + (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat))) = N3.frac (-1004880878632169713687508575827694154683798273960184536532693701480412055031888407555245765127746256258013128208850951745124959316989580320270443546529024037229) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-46560604031 : Int) * 1099511627776 - (-93121208063 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G025082P08AtanUp - q11EdgeS002G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1004880878632169713687508575827694154683798273960184536532693701480412055031888407555245765127746256258013128208850951745124959316989580320270443546529024037229 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) + (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P08AtanUp - q11EdgeS002G025082P08AtanDown)) = N3.frac (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G025082P08AtanSeries.lo = N3.frac (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5f906b24e0e21e0
  have hBridge53 : q11EdgeS002G025082P08AtanSeries.hi = N3.frac (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65f26dcb79236a0
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) - (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat))) = q11EdgeS002G025082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G025082P08AtanDown * q11EdgeS002G025082P08AtanH0) + (((-q11EdgeS002G025082P08AtanDown) * q11EdgeS002G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P08AtanUp - q11EdgeS002G025082P08AtanDown)) = q11EdgeS002G025082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4bd39a3c299e36f8 : q11EdgeS002G025082P08AtanShifted.lo = N3.frac (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb4dd5ca5ed31a41 : q11EdgeS002G025082P08AtanShifted.hi = N3.frac (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanShifted_exact : atanS q11EdgeS002G025082P08AtanReduced = q11EdgeS002G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P08AtanReduced q11EdgeS002G025082P08AtanRatio q11EdgeS002G025082P08AtanIndex q11EdgeS002G025082P08AtanSeries q11EdgeS002G025082P08AtanShifted
    q11EdgeS002G025082P08AtanIndex_exact q11EdgeS002G025082P08AtanRatio_exact q11EdgeS002G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G025082P08AtanSeries.lo = N3.frac (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5f906b24e0e21e0
  have hBridge9 : q11EdgeS002G025082P08AtanSeries.hi = N3.frac (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e65f26dcb79236a0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1004880878632190820453791176147973070695005809004545602462391393219559293899914440309858710855210203935007610585281582381809373517023683646574121301565389287059 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G025082P08AtanSeries.lo) = N3.frac (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1004880878621352854960663662745956920282564952710765643968359576442685076166786494480235277254029395610898128528782151428789285368656853084541709637942728577389 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G025082P08AtanSeries.hi) = N3.frac (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G025082P08AtanShifted.lo = N3.frac (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bd39a3c299e36f8
  have hBridge21 : q11EdgeS002G025082P08AtanShifted.hi = N3.frac (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb4dd5ca5ed31a41
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G025082P08AtanSeries.lo) = q11EdgeS002G025082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G025082P08AtanSeries.hi) = q11EdgeS002G025082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G025082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6dd6aea1c3d95166 : q11EdgeS002G025082P08AtanPositive.lo = N3.frac (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c75c5768770a746d : q11EdgeS002G025082P08AtanPositive.hi = N3.frac (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P08AtanPositive_exact : atanP q11EdgeS002G025082P08AtanMagnitude = q11EdgeS002G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P08AtanMagnitude q11EdgeS002G025082P08AtanReduced q11EdgeS002G025082P08AtanShifted q11EdgeS002G025082P08AtanPositive
    q11EdgeS002G025082P08AtanReduced_exact q11EdgeS002G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08AtanMagnitude = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (5735959133447641230751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4807426455797641230750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P08AtanShifted.lo = N3.frac (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bd39a3c299e36f8
  have hBridge24 : q11EdgeS002G025082P08AtanShifted.hi = N3.frac (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb4dd5ca5ed31a41
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (182029202763606941703944445065708558437758954037153955905815436891399058926434006960899615417434030471243588352993496152393304622625381157885120301992634642484812654410976291 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P08AtanShifted.hi) = N3.frac (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (182029202762573352768386694621833368363329142315104530209264074844978888049293984519445553839479386597579290179910060046091384698143196582314914675310193037824724209889194973 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P08AtanShifted.lo) = N3.frac (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P08AtanPositive.lo = N3.frac (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dd6aea1c3d95166
  have hBridge46 : q11EdgeS002G025082P08AtanPositive.hi = N3.frac (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c75c5768770a746d
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P08AtanShifted.hi) = q11EdgeS002G025082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P08AtanShifted.lo) = q11EdgeS002G025082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P08AtanValue_exact : atanI q11EdgeS002G025082P08AtanArgument = q11EdgeS002G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P08AtanArgument q11EdgeS002G025082P08AtanMagnitude q11EdgeS002G025082P08AtanPositive q11EdgeS002G025082P08AtanValue
    q11EdgeS002G025082P08AtanMagnitude_exact q11EdgeS002G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08AtanArgument = N3.frac (5735959133447641230751) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (5735959133447641230751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735959133447641230751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P08AtanPositive.lo = N3.frac (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6dd6aea1c3d95166
  have hBridge10 : q11EdgeS002G025082P08AtanPositive.hi = N3.frac (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c75c5768770a746d
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1550651447805 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 890614432038199682068760119458201616589278441520896087010444624490684714345864878898594408003410107043209058638705576580004523548213149108528416230177651451765938243453845504 rfl
  have hInt13 : (1599614872502585129832437757077783630556812800880686548547090895929571491395466120162839303636403458104654629031456741879162788874277087719584400619439284137783258094215640029 : Int) * 1099511627776 < ((1550651447805 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 243615413597813475890810110492561489653788027433025862545515834554625646108354854368458678987515683409573177411493988024689255844936139584449918579541132548234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P08AtanPositive.lo) = N3.frac (1550651447805) 1099511627776 := root129_rdn_cert (1550651447805 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1550651447807 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 892827645624046400344056844200565763570752547301525056670289173687317359611976938345673111505693289594011372901611741994784461393506989129110728167303982308716702187957256191 rfl
  have hInt17 : (1599614872503618718773666656749838886421040463752489789774857590320761272020385944899519917016629200644654192639494806937728619979010270118178075143087472185908238212786015267 : Int) * 1099511627776 ≤ (1550651447807 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241402200011966757615513385750197342672313921652396892885671285357993000842242794921379975485232500858770863148587822609909317999642299563867606642414801691283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS002G025082P08AtanPositive.hi) = N3.frac (1550651447807) 1099511627776 := root129_rup_cert (1550651447807 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P08AtanValue.lo = N3.frac (1550651447805) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P08AtanValue.hi = N3.frac (1550651447807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1550651447805 : Int) * 1099511627776 = (1550651447805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P08AtanPositive.lo) = q11EdgeS002G025082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1550651447807 : Int) * 1099511627776 = (1550651447807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P08AtanPositive.hi) = q11EdgeS002G025082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P08 : EV := ⟨⟨((-786958317215 : Rat) / 1099511627776), ((-393479158593 : Rat) / 549755813888)⟩, ⟨((315990800753 : Rat) / 2199023255552), ((315990800801 : Rat) / 2199023255552)⟩, ⟨((1550651447805 : Rat) / 1099511627776), ((1550651447807 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P08AtU_exact : edge q11EdgeS002G025082P08U q11EdgeS002G025082Y = q11EdgeS002G025082P08 := by
  refine q11Edge082_exact q11EdgeS002G025082P08U q11EdgeS002G025082Y q11EdgeS002G025082P08LogArgument q11EdgeS002G025082P08AtanArgument q11EdgeS002G025082P08LogValue q11EdgeS002G025082P08AtanValue q11EdgeS002G025082P08
    q11EdgeS002G025082P08LogArgument_exact q11EdgeS002G025082P08AtanArgument_exact q11EdgeS002G025082P08LogValue_exact q11EdgeS002G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P08U = N3.frac (5735959133447641230751) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (5735959133447641230751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5735959133447641230751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P08LogValue.lo = N3.frac (315990800753) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082P08LogValue.hi = N3.frac (315990800801) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315990800753 : Int) * (2199023255552 : Int) = (315990800753 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) = N3.frac (315990800753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315990800801 : Int) * (2199023255552 : Int) = (315990800801 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) = N3.frac (315990800801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P08AtanValue.lo = N3.frac (1550651447805) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P08AtanValue.hi = N3.frac (1550651447807) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315990800753 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883032454799 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1883032454799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5735959133447641230751 : Int) * (-1883032454799 : Int) * (11067423759730006546935174922240000 : Int) = (-10800997207682656694877301136324049 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10800997207682656694877301136324049) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1550651447805 : Int) * (37757313590781954649751552 : Int) = (9824171267277741983203125 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.lo) = N3.frac (9824171267277741983203125) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10800997207682656694877301136324049 : Int) * 37757313590781954649751552 + (9824171267277741983203125 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (-7921336125818204964760801136324049 : Int) * 11067423759730006546935174922240000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.lo)) = N3.frac (-7921336125818204964760801136324049) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315990800801 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883032454751 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1883032454751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5735959133447641230751 : Int) * (-1883032454751 : Int) * (11067423759730006546935174922240000 : Int) = (-10800997207407330656471814357248001 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10800997207407330656471814357248001) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1550651447807 : Int) * (37757313590781954649751552 : Int) = (9824171267290413007734375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.hi) = N3.frac (9824171267290413007734375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10800997207407330656471814357248001 : Int) * 37757313590781954649751552 + (9824171267290413007734375 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (-7921336125539164795644714357248001 : Int) * 11067423759730006546935174922240000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.hi)) = N3.frac (-7921336125539164795644714357248001) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-786958317215 : Int) * 11067423759730006546935174922240000 ≤ (-7921336125818204964760801136324049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3226354258484996620173281356414976 rfl
  have hInt80 : (-7921336125818204964760801136324049 : Int) * 1099511627776 < ((-786958317215 : Int)+1) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7841069501245009926761893565825023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.lo))) = N3.frac (-786958317215) 1099511627776 := root129_rdn_cert (-786958317215 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-786958317186 : Int)-1) * 11067423759730006546935174922240000 < (-7921336125539164795644714357248001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146399545763710875166817306804223 rfl
  have hInt84 : (-7921336125539164795644714357248001 : Int) * 1099511627776 ≤ (-786958317186 : Int) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10921024213966295671768357615435776 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.hi))) = N3.frac (-786958317186) 1099511627776 := root129_rup_cert (-786958317186 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P08.g.lo = N3.frac (-786958317215) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-786958317215 : Int) * 1099511627776 = (-786958317215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.lo))) = q11EdgeS002G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P08.g.hi = N3.frac (-393479158593) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-786958317186 : Int) * 549755813888 = (-393479158593 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P08AtanValue.hi))) = q11EdgeS002G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P08.l.lo = N3.frac (315990800753) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315990800753 : Int) * 2199023255552 = (315990800753 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.lo) = q11EdgeS002G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P08.l.hi = N3.frac (315990800801) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315990800801 : Int) * 2199023255552 = (315990800801 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P08LogValue.hi) = q11EdgeS002G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P08.a.lo = N3.frac (1550651447805) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1550651447805 : Int) * 1099511627776 = (1550651447805 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P08AtanValue.lo = q11EdgeS002G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P08.a.hi = N3.frac (1550651447807) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1550651447807 : Int) * 1099511627776 = (1550651447807 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P08AtanValue.hi = q11EdgeS002G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P08_exact : edge (q11EdgeS002G025082X - pinnedEdge 8) q11EdgeS002G025082Y = q11EdgeS002G025082P08 := by
  rw [q11EdgeS002G025082P08U_exact]
  exact q11EdgeS002G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
