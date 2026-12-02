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
def q11EdgeS002G025082P04U : Rat := ((8252399951385206853251 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082P04LogArgument : Rat := ((68964277891086443244457717501193537449269001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082P04AtanArgument : Rat := ((8252399951385206853251 : Rat) / 928532677650000000000)
theorem q11EdgeS002G025082P04U_exact : q11EdgeS002G025082X - pinnedEdge 4 = q11EdgeS002G025082P04U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (24 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (8252399951385206853251 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 4) = N3.frac (8252399951385206853251) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P04U = N3.frac (8252399951385206853251) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8252399951385206853251 : Int) * 5032881635875131245000 = (8252399951385206853251 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 4) = q11EdgeS002G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P04LogArgument_exact : q11EdgeS002G025082P04U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P04LogArgument := by
  have hBridge1 : q11EdgeS002G025082P04U = N3.frac (8252399951385206853251) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8252399951385206853251 : Int) * (8252399951385206853251 : Int) * (25329897560729137168116225845975250025000000 : Int) = (68102104957622564434935217501193537449269001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082P04U * q11EdgeS002G025082P04U) = N3.frac (68102104957622564434935217501193537449269001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04U ^ 2) = (q11EdgeS002G025082P04U * q11EdgeS002G025082P04U) := pow_two q11EdgeS002G025082P04U
  have hBridge8 : (q11EdgeS002G025082P04U ^ 2) = N3.frac (68102104957622564434935217501193537449269001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68102104957622564434935217501193537449269001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P04U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P04LogArgument = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 = (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P04U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P04AtanArgument_exact : q11EdgeS002G025082P04U / q11EdgeS002G025082Y = q11EdgeS002G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P04U = N3.frac (8252399951385206853251) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8252399951385206853251 : Int) * 4395529812991381 * (928532677650000000000 : Int) = (8252399951385206853251 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P04U / q11EdgeS002G025082Y) = N3.frac (8252399951385206853251) (928532677650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P04AtanArgument = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hInt10 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8252399951385206853251 : Int) * 928532677650000000000 = (8252399951385206853251 : Int) * 928532677650000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P04U / q11EdgeS002G025082Y) = q11EdgeS002G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P04LogK : Int := 2
def q11EdgeS002G025082P04LogDown : Rat := ((374197256723 : Rat) / 549755813888)
def q11EdgeS002G025082P04LogUp : Rat := ((748394513447 : Rat) / 1099511627776)
def q11EdgeS002G025082P04LogY : Rat := ((-175558557165 : Rat) / 923953070611)
theorem q11EdgeS002G025082P04LogK_exact : logRed q11EdgeS002G025082P04LogArgument = q11EdgeS002G025082P04LogK := by
  have hBridge1 : q11EdgeS002G025082P04LogArgument = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7996238255545420522449833658073467488268999 : Int) * 68964277891086443244457717501193537449269001 + (21770905145456762650084151543697623926642216 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P04LogArgument.num = (68964277891086443244457717501193537449269001 : Int) ∧ q11EdgeS002G025082P04LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (-7996238255545420522449833658073467488268999) (21770905145456762650084151543697623926642216) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68964277891086443244457717501193537449269001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68964277891086443244457717501193537449269001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68964277891086443244457717501193537449269001 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50659795121458274336232451691950500050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68964277891086443244457717501193537449269001 : Int) * 1 * (50659795121458274336232451691950500050000000 : Int) = (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P04LogArgument / pow2z (1 : Int)) = N3.frac (68964277891086443244457717501193537449269001) (50659795121458274336232451691950500050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50659795121458274336232451691950500050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50659795121458274336232451691950500049999999 rfl
  have hInt41 : (4 : Int) * 50659795121458274336232451691950500050000000 < (68964277891086443244457717501193537449269001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4253653187426232388443345735778612147807002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G025082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68964277891086443244457717501193537449269001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G025082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G025082P04LogDown_exact : rdn (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK) = q11EdgeS002G025082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogArgument = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68964277891086443244457717501193537449269001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK) = N3.frac (68964277891086443244457717501193537449269001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748394513446 : Int) * 101319590242916548672464903383901000100000000 ≤ (68964277891086443244457717501193537449269001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29244261128995074636881664385076966207371776 rfl
  have hInt18 : (68964277891086443244457717501193537449269001 : Int) * 1099511627776 < ((748394513446 : Int)+1) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72075329113921474035583238998824033892628223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK)) = N3.frac (748394513446) 1099511627776 := root129_rdn_cert (748394513446 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P04LogDown = N3.frac (374197256723) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748394513446 : Int) * 549755813888 = (374197256723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK)) = q11EdgeS002G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P04LogUp_exact : rup (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK) = q11EdgeS002G025082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogArgument = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68964277891086443244457717501193537449269001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (68964277891086443244457717501193537449269001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK) = N3.frac (68964277891086443244457717501193537449269001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748394513447 : Int)-1) * 101319590242916548672464903383901000100000000 < (68964277891086443244457717501193537449269001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29244261128995074636881664385076966207371775 rfl
  have hInt18 : (68964277891086443244457717501193537449269001 : Int) * 1099511627776 ≤ (748394513447 : Int) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72075329113921474035583238998824033892628224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK)) = N3.frac (748394513447) 1099511627776 := root129_rup_cert (748394513447 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P04LogUp = N3.frac (748394513447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748394513447 : Int) * 1099511627776 = (748394513447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P04LogArgument / pow2z q11EdgeS002G025082P04LogK)) = q11EdgeS002G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P04LogY_exact : logCoordinate q11EdgeS002G025082P04LogDown = q11EdgeS002G025082P04LogY := by
  have hBridge1 : q11EdgeS002G025082P04LogDown = N3.frac (374197256723) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((374197256723 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175558557165 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P04LogDown - (1 : Rat)) = N3.frac (-175558557165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((374197256723 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923953070611 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P04LogDown + (1 : Rat)) = N3.frac (923953070611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175558557165 : Int) * 549755813888 * (923953070611 : Int) = (-175558557165 : Int) * 549755813888 * (923953070611 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P04LogDown - (1 : Rat)) / (q11EdgeS002G025082P04LogDown + (1 : Rat))) = N3.frac (-175558557165) (923953070611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P04LogDown = ((q11EdgeS002G025082P04LogDown - (1 : Rat)) / (q11EdgeS002G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P04LogDown = N3.frac (-175558557165) (923953070611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt23 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175558557165 : Int) * 923953070611 = (-175558557165 : Int) * 923953070611 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P04LogDown = q11EdgeS002G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P04LogH0 : Rat := ((35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052 : Rat) / 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277)
def q11EdgeS002G025082P04LogH1 : Rat := ((41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557 : Rat) / 122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311)
def q11EdgeS002G025082P04LogH2 : Rat := ((49177143691045966635640849188914438188121202457079161892082420347817042272 : Rat) / 239530161981524579046976723409742387020575907333670936269543121553214436985)
def q11EdgeS002G025082P04LogH3 : Rat := ((8248397227200559441030950660568286545476250467751 : Rat) / 56116474347629761497614716134146732194000088176157)
def q11EdgeS002G025082P04LogH4 : Rat := ((9667969306551160226581556 : Rat) / 84515238392458059639418779)
def q11EdgeS002G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P04LogP1 : Rat := ((30820806993856572837225 : Rat) / 853689276691495551913321)
def q11EdgeS002G025082P04LogP2 : Rat := ((949922143752558234232849978454321686345700625 : Rat) / 728785381138048850618372936807100418103897249041)
def q11EdgeS002G025082P04LogP3 : Rat := ((29277367051788075593100537721313725588937520885420453951536705765625 : Rat) / 622156264887076828693446034830499706546950408658885548752060055982375161)
def q11EdgeS002G025082P04LogP4 : Rat := ((902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625 : Rat) / 531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681)
def q11EdgeS002G025082P04LogP5 : Rat := ((27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625 : Rat) / 453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601)
def q11EdgeS002G025082P04LogP6 : Rat := ((857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625 : Rat) / 387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921)
theorem q11EdgeS002G025082P04LogH6_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 6 0 = q11EdgeS002G025082P04LogH6 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P04LogH5_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 5 1 = q11EdgeS002G025082P04LogH5 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 853689276691495551913321 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH6)) = q11EdgeS002G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 5 0 q11EdgeS002G025082P04LogH6 q11EdgeS002G025082P04LogH5 q11EdgeS002G025082P04LogH6_exact hBridge32
theorem q11EdgeS002G025082P04LogH4_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 4 2 = q11EdgeS002G025082P04LogH4 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH4 = N3.frac (9667969306551160226581556) (84515238392458059639418779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9390582043606451071046531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (1 : Int) * (9390582043606451071046531 : Int) = (30820806993856572837225 : Int) * 853689276691495551913321 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH5) = N3.frac (30820806993856572837225) (9390582043606451071046531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9390582043606451071046531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84515238392458059639418779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9390582043606451071046531 + (30820806993856572837225 : Int) * 9) * (84515238392458059639418779 : Int) = (9667969306551160226581556 : Int) * 9 * 9390582043606451071046531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH5)) = N3.frac (9667969306551160226581556) (84515238392458059639418779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84515238392458059639418779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84515238392458059639418779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9667969306551160226581556 : Int) * 84515238392458059639418779 = (9667969306551160226581556 : Int) * 84515238392458059639418779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH5)) = q11EdgeS002G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 4 1 q11EdgeS002G025082P04LogH5 q11EdgeS002G025082P04LogH4 q11EdgeS002G025082P04LogH5_exact hBridge32
theorem q11EdgeS002G025082P04LogH3_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 3 3 = q11EdgeS002G025082P04LogH3 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH3 = N3.frac (8248397227200559441030950660568286545476250467751) (56116474347629761497614716134146732194000088176157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH4 = N3.frac (9667969306551160226581556) (84515238392458059639418779) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84515238392458059639418779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8016639192518537356802102304878104599142869739451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (9667969306551160226581556 : Int) * (8016639192518537356802102304878104599142869739451 : Int) = (33108290668860297746978336527168849476197246900 : Int) * 853689276691495551913321 * 84515238392458059639418779 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH4) = N3.frac (33108290668860297746978336527168849476197246900) (8016639192518537356802102304878104599142869739451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8016639192518537356802102304878104599142869739451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56116474347629761497614716134146732194000088176157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8016639192518537356802102304878104599142869739451 + (33108290668860297746978336527168849476197246900 : Int) * 7) * (56116474347629761497614716134146732194000088176157 : Int) = (8248397227200559441030950660568286545476250467751 : Int) * 7 * 8016639192518537356802102304878104599142869739451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH4)) = N3.frac (8248397227200559441030950660568286545476250467751) (56116474347629761497614716134146732194000088176157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56116474347629761497614716134146732194000088176157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56116474347629761497614716134146732194000088176157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8248397227200559441030950660568286545476250467751 : Int) * 56116474347629761497614716134146732194000088176157 = (8248397227200559441030950660568286545476250467751 : Int) * 56116474347629761497614716134146732194000088176157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH4)) = q11EdgeS002G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 3 2 q11EdgeS002G025082P04LogH4 q11EdgeS002G025082P04LogH3 q11EdgeS002G025082P04LogH4_exact hBridge32
theorem q11EdgeS002G025082P04LogH2_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 2 4 = q11EdgeS002G025082P04LogH2 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH2 = N3.frac (49177143691045966635640849188914438188121202457079161892082420347817042272) (239530161981524579046976723409742387020575907333670936269543121553214436985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH3 = N3.frac (8248397227200559441030950660568286545476250467751) (56116474347629761497614716134146732194000088176157) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56116474347629761497614716134146732194000088176157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47906032396304915809395344681948477404115181466734187253908624310642887397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (8248397227200559441030950660568286545476250467751 : Int) * (47906032396304915809395344681948477404115181466734187253908624310642887397 : Int) = (254222258948210165249100901393192156801204198068994927634759207434830975 : Int) * 853689276691495551913321 * 56116474347629761497614716134146732194000088176157 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH3) = N3.frac (254222258948210165249100901393192156801204198068994927634759207434830975) (47906032396304915809395344681948477404115181466734187253908624310642887397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47906032396304915809395344681948477404115181466734187253908624310642887397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239530161981524579046976723409742387020575907333670936269543121553214436985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47906032396304915809395344681948477404115181466734187253908624310642887397 + (254222258948210165249100901393192156801204198068994927634759207434830975 : Int) * 5) * (239530161981524579046976723409742387020575907333670936269543121553214436985 : Int) = (49177143691045966635640849188914438188121202457079161892082420347817042272 : Int) * 5 * 47906032396304915809395344681948477404115181466734187253908624310642887397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH3)) = N3.frac (49177143691045966635640849188914438188121202457079161892082420347817042272) (239530161981524579046976723409742387020575907333670936269543121553214436985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239530161981524579046976723409742387020575907333670936269543121553214436985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239530161981524579046976723409742387020575907333670936269543121553214436985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49177143691045966635640849188914438188121202457079161892082420347817042272 : Int) * 239530161981524579046976723409742387020575907333670936269543121553214436985 = (49177143691045966635640849188914438188121202457079161892082420347817042272 : Int) * 239530161981524579046976723409742387020575907333670936269543121553214436985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH3)) = q11EdgeS002G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 2 3 q11EdgeS002G025082P04LogH3 q11EdgeS002G025082P04LogH2 q11EdgeS002G025082P04LogH3_exact hBridge32
theorem q11EdgeS002G025082P04LogH1_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 1 5 = q11EdgeS002G025082P04LogH1 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH1 = N3.frac (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557) (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH2 = N3.frac (49177143691045966635640849188914438188121202457079161892082420347817042272) (239530161981524579046976723409742387020575907333670936269543121553214436985) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239530161981524579046976723409742387020575907333670936269543121553214436985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (49177143691045966635640849188914438188121202457079161892082420347817042272 : Int) * (40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437 : Int) = (303135850842175833093252984037427212916593797311456016375782382275338225360461784666026960035040 : Int) * 853689276691495551913321 * 239530161981524579046976723409742387020575907333670936269543121553214436985 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH2) = N3.frac (303135850842175833093252984037427212916593797311456016375782382275338225360461784666026960035040) (40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437 + (303135850842175833093252984037427212916593797311456016375782382275338225360461784666026960035040 : Int) * 3) * (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 : Int) = (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557 : Int) * 3 * 40896866145560896964423969335155092804053096423376468808245908295966581344761531820840143307315437 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH2)) = N3.frac (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557) (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557 : Int) * 122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 = (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557 : Int) * 122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH2)) = q11EdgeS002G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 1 4 q11EdgeS002G025082P04LogH2 q11EdgeS002G025082P04LogH1 q11EdgeS002G025082P04LogH2_exact hBridge32
theorem q11EdgeS002G025082P04LogH0_exact : hsum (q11EdgeS002G025082P04LogY ^ 2) 0 6 = q11EdgeS002G025082P04LogH0 := by
  have hBridge1 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt2 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge6 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge8 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P04LogH0 = N3.frac (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052) (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P04LogH1 = N3.frac (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557) (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311) := rfl
  have hInt19 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30820806993856572837225 : Int) * (41806273698087424463703728287267374442802877815310836857373255442792596020842917174838224187420557 : Int) * (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) = (429501030927031660370551593901783261219441173286434972538022529344868888987762294355856802159950034963384849221259944775 : Int) * 853689276691495551913321 * 122690598436682690893271908005465278412159289270129406424737724887899744034284595462520429921946311 := rfl
  have hBridge23 : ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH1) = N3.frac (429501030927031660370551593901783261219441173286434972538022529344868888987762294355856802159950034963384849221259944775) (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 + (429501030927031660370551593901783261219441173286434972538022529344868888987762294355856802159950034963384849221259944775 : Int) * 1) * (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) = (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052 : Int) * 1 * 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH1)) = N3.frac (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052) (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052 : Int) * 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 = (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052 : Int) * 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P04LogY ^ 2) * q11EdgeS002G025082P04LogH1)) = q11EdgeS002G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 0 5 q11EdgeS002G025082P04LogH1 q11EdgeS002G025082P04LogH0 q11EdgeS002G025082P04LogH1_exact hBridge32
theorem q11EdgeS002G025082P04LogP0_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P04LogP0 := by
  have hBridge1 : q11EdgeS002G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P04LogP1_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P04LogP1 := by
  have hBridge1 : q11EdgeS002G025082P04LogP1 = N3.frac (30820806993856572837225) (853689276691495551913321) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30820806993856572837225 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 1 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP0 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30820806993856572837225 : Int) * 853689276691495551913321 = (30820806993856572837225 : Int) * 853689276691495551913321 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP0 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 0 q11EdgeS002G025082P04LogP0 q11EdgeS002G025082P04LogP1 q11EdgeS002G025082P04LogP0_exact hBridge19
theorem q11EdgeS002G025082P04LogP2_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P04LogP2 := by
  have hBridge1 : q11EdgeS002G025082P04LogP2 = N3.frac (949922143752558234232849978454321686345700625) (728785381138048850618372936807100418103897249041) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP1 = N3.frac (30820806993856572837225) (853689276691495551913321) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728785381138048850618372936807100418103897249041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30820806993856572837225 : Int) * (30820806993856572837225 : Int) * (728785381138048850618372936807100418103897249041 : Int) = (949922143752558234232849978454321686345700625 : Int) * 853689276691495551913321 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP1 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (949922143752558234232849978454321686345700625) (728785381138048850618372936807100418103897249041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728785381138048850618372936807100418103897249041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728785381138048850618372936807100418103897249041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (949922143752558234232849978454321686345700625 : Int) * 728785381138048850618372936807100418103897249041 = (949922143752558234232849978454321686345700625 : Int) * 728785381138048850618372936807100418103897249041 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP1 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 1 q11EdgeS002G025082P04LogP1 q11EdgeS002G025082P04LogP2 q11EdgeS002G025082P04LogP1_exact hBridge19
theorem q11EdgeS002G025082P04LogP3_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P04LogP3 := by
  have hBridge1 : q11EdgeS002G025082P04LogP3 = N3.frac (29277367051788075593100537721313725588937520885420453951536705765625) (622156264887076828693446034830499706546950408658885548752060055982375161) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP2 = N3.frac (949922143752558234232849978454321686345700625) (728785381138048850618372936807100418103897249041) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (728785381138048850618372936807100418103897249041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (622156264887076828693446034830499706546950408658885548752060055982375161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949922143752558234232849978454321686345700625 : Int) * (30820806993856572837225 : Int) * (622156264887076828693446034830499706546950408658885548752060055982375161 : Int) = (29277367051788075593100537721313725588937520885420453951536705765625 : Int) * 728785381138048850618372936807100418103897249041 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP2 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (29277367051788075593100537721313725588937520885420453951536705765625) (622156264887076828693446034830499706546950408658885548752060055982375161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (622156264887076828693446034830499706546950408658885548752060055982375161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (622156264887076828693446034830499706546950408658885548752060055982375161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29277367051788075593100537721313725588937520885420453951536705765625 : Int) * 622156264887076828693446034830499706546950408658885548752060055982375161 = (29277367051788075593100537721313725588937520885420453951536705765625 : Int) * 622156264887076828693446034830499706546950408658885548752060055982375161 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP2 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 2 q11EdgeS002G025082P04LogP2 q11EdgeS002G025082P04LogP3 q11EdgeS002G025082P04LogP2_exact hBridge19
theorem q11EdgeS002G025082P04LogP4_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P04LogP4 := by
  have hBridge1 : q11EdgeS002G025082P04LogP4 = N3.frac (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625) (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP3 = N3.frac (29277367051788075593100537721313725588937520885420453951536705765625) (622156264887076828693446034830499706546950408658885548752060055982375161) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (622156264887076828693446034830499706546950408658885548752060055982375161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29277367051788075593100537721313725588937520885420453951536705765625 : Int) * (30820806993856572837225 : Int) * (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 : Int) = (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625 : Int) * 622156264887076828693446034830499706546950408658885548752060055982375161 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP3 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625) (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625 : Int) * 531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 = (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625 : Int) * 531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP3 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 3 q11EdgeS002G025082P04LogP3 q11EdgeS002G025082P04LogP4 q11EdgeS002G025082P04LogP3_exact hBridge19
theorem q11EdgeS002G025082P04LogP5_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P04LogP5 := by
  have hBridge1 : q11EdgeS002G025082P04LogP5 = N3.frac (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625) (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP4 = N3.frac (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625) (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (902352079191455910755873520973331261009027421427501575232839276535673677722016422125390625 : Int) * (30820806993856572837225 : Int) * (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 : Int) = (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625 : Int) * 531128131760531129408103497859157049403286966537356737769427380467098459022877036634287575419681 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP4 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625) (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625 : Int) * 453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 = (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625 : Int) * 453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP4 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 4 q11EdgeS002G025082P04LogP4 q11EdgeS002G025082P04LogP5 q11EdgeS002G025082P04LogP4_exact hBridge19
theorem q11EdgeS002G025082P04LogP6_exact : (q11EdgeS002G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P04LogP6 := by
  have hBridge1 : q11EdgeS002G025082P04LogP6 = N3.frac (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625) (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921) := rfl
  have hBridge2 : q11EdgeS002G025082P04LogP5 = N3.frac (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625) (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601) := rfl
  have hBridge3 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hInt4 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge8 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge10 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge9.trans hBridge8
  have hInt11 : (453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27811219273265044400724713804493035272005917488263788227164789161436102029395330424156177179404629737367666015625 : Int) * (30820806993856572837225 : Int) * (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 : Int) = (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625 : Int) * 453418390633153165848305733430820215234671901524395618075031830397831715810849635690216546781729819474106532009109470601 * 853689276691495551913321 := rfl
  have hBridge15 : (q11EdgeS002G025082P04LogP5 * (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625) (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625 : Int) * 387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 = (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625 : Int) * 387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 := rfl
  have hBridge19 : (q11EdgeS002G025082P04LogP5 * (q11EdgeS002G025082P04LogY ^ 2)) = q11EdgeS002G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04LogY ^ 2) 5 q11EdgeS002G025082P04LogP5 q11EdgeS002G025082P04LogP6 q11EdgeS002G025082P04LogP5_exact hBridge19
def q11EdgeS002G025082P04LogPositive : QI := ⟨((137659300851 : Rat) / 137438953472), ((550637204365 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P04LogPositive_exact : logPos q11EdgeS002G025082P04LogArgument q11EdgeS002G025082P04LogK = q11EdgeS002G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P04LogArgument q11EdgeS002G025082P04LogK q11EdgeS002G025082P04LogDown q11EdgeS002G025082P04LogUp q11EdgeS002G025082P04LogY q11EdgeS002G025082P04LogH0 q11EdgeS002G025082P04LogP6 q11EdgeS002G025082P04LogPositive
    q11EdgeS002G025082P04LogDown_exact q11EdgeS002G025082P04LogUp_exact q11EdgeS002G025082P04LogY_exact q11EdgeS002G025082P04LogH0_exact q11EdgeS002G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04LogDown = N3.frac (374197256723) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P04LogUp = N3.frac (748394513447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P04LogY = N3.frac (-175558557165) (923953070611) := rfl
  have hBridge7 : q11EdgeS002G025082P04LogH0 = N3.frac (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052) (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277) := rfl
  have hBridge8 : q11EdgeS002G025082P04LogP6 = N3.frac (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625) (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (374197256723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374197256722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923953070611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923953070610 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175558557165 : Int) * 1 < (0 : Int) * 923953070611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175558557164 rfl
  have hBridge16 : q11EdgeS002G025082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082P04LogY) = N3.frac (175558557165) (923953070611) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175558557165) (923953070611))
  have hInt18 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175558557165 : Int) * (35342717109679825430690093068074939834289177590664897564315473469977911006423184242502530904353146134469587813922689181052 : Int) * (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) = (-6204716422066149207721027449290804561401992211191580389403747313273158000708427273018707794429060952995877909184533811482244576837580 : Int) * 923953070611 * 34913216078752793770319541474173156573069736417378462591777450940633042117435421948146674102193196099506202964701429236277 := rfl
  have hBridge22 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0) = N3.frac (-6204716422066149207721027449290804561401992211191580389403747313273158000708427273018707794429060952995877909184533811482244576837580) (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6204716422066149207721027449290804561401992211191580389403747313273158000708427273018707794429060952995877909184533811482244576837580 : Int) * (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) = (-12409432844132298415442054898581609122803984422383160778807494626546316001416854546037415588858121905991755818369067622964489153675160 : Int) * 1 * 32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) = N3.frac (-12409432844132298415442054898581609122803984422383160778807494626546316001416854546037415588858121905991755818369067622964489153675160) (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357642292821283453245573090034983557551017794704119412095192475186010329699080653206958818292304932749255084501304801972053706841105445252528333526340557731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175558557165 : Int) * (857164221485125993407898995165186944280926362035355667980382965071129515619879341969242100267727047149109535676901075547605117431640625 : Int) * (357642292821283453245573090034983557551017794704119412095192475186010329699080653206958818292304932749255084501304801972053706841105445252528333526340557731 : Int) = (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 923953070611 * 387078417938238508028670072636336543770795811588312782179221900604221974639795316337921665231151616058834511031341576398359717189648666949775921 := rfl
  have hBridge32 : ((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) = N3.frac (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125) (357642292821283453245573090034983557551017794704119412095192475186010329699080653206958818292304932749255084501304801972053706841105445252528333526340557731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923953070611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175558557165 : Int) * (-175558557165 : Int) * (853689276691495551913321 : Int) = (30820806993856572837225 : Int) * 923953070611 * 923953070611 := rfl
  have hBridge37 : (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) = N3.frac (30820806993856572837225) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082P04LogY ^ 2) = (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogY) := pow_two q11EdgeS002G025082P04LogY
  have hBridge39 : (q11EdgeS002G025082P04LogY ^ 2) = N3.frac (30820806993856572837225) (853689276691495551913321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 853689276691495551913321 - (30820806993856572837225 : Int) * 1) * (853689276691495551913321 : Int) = (822868469697638979076096 : Int) * 1 * 853689276691495551913321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2)) = N3.frac (822868469697638979076096) (853689276691495551913321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (357642292821283453245573090034983557551017794704119412095192475186010329699080653206958818292304932749255084501304801972053706841105445252528333526340557731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (853689276691495551913321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (344730306714810994208255134003905683622934665116330835534317824411562517690665253533720484356142243650423669900495938889238412557076789756219890999551328256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (822868469697638979076096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 853689276691495551913321 * (344730306714810994208255134003905683622934665116330835534317824411562517690665253533720484356142243650423669900495938889238412557076789756219890999551328256 : Int) = (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 357642292821283453245573090034983557551017794704119412095192475186010329699080653206958818292304932749255084501304801972053706841105445252528333526340557731 * (822868469697638979076096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))) = N3.frac (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125) (344730306714810994208255134003905683622934665116330835534317824411562517690665253533720484356142243650423669900495938889238412557076789756219890999551328256) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (344730306714810994208255134003905683622934665116330835534317824411562517690665253533720484356142243650423669900495938889238412557076789756219890999551328256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * (172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 : Int) = (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 1 * 344730306714810994208255134003905683622934665116330835534317824411562517690665253533720484356142243650423669900495938889238412557076789756219890999551328256 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2)))) = N3.frac (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125) (172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G025082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G025082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((748394513447 : Int) * 549755813888 - (374197256723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748394513446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (374197256723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (748394513446 : Int) = (1 : Int) * 1099511627776 * (374197256723 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) / q11EdgeS002G025082P04LogDown) = N3.frac (1) (748394513446) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12409432844132298415442054898581609122803984422383160778807494626546316001416854546037415588858121905991755818369067622964489153675160 : Int) * 172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 - (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247) * (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) = (-5105665518720535621688849735036061447588546167169412541642717371793377459702461997465985587624894666603246965032140399728904453837864869331959078922362253305 : Int) * 32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 * 172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) = N3.frac (-5105665518720535621688849735036061447588546167169412541642717371793377459702461997465985587624894666603246965032140399728904453837864869331959078922362253305) (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5105665518720535621688849735036061447588546167169412541642717371793377459702461997465985587624894666603246965032140399728904453837864869331959078922362253305 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) * (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Int) = (6338784777190956573063145335353678735057710408860285330686342119199134963044625507769081781952291431296208966545140985257594402787258062527334838993754753930071115070773427 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogK : Rat) * L2.lo)) = N3.frac (6338784777190956573063145335353678735057710408860285330686342119199134963044625507769081781952291431296208966545140985257594402787258062527334838993754753930071115070773427) (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12409432844132298415442054898581609122803984422383160778807494626546316001416854546037415588858121905991755818369067622964489153675160 : Int) * 172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 + (150482513977389212910928048905253530775454680548539473788240822872032089359071347867509772931576420611543596697979844441574216687469218643798828125 : Int) * 32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247) * (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) = (-5105665495546228469170910946753141916179502427749391737167638408404290737409520236168998016028389635140478190854426508240008409835435499461699407777342722055 : Int) * 32258173200868980599281572219719853567998260953073240814571173196948309532570547369488543157328515145690824530077277187678462783755247 * 172365153357405497104127567001952841811467332558165417767158912205781258845332626766860242178071121825211834950247969444619206278538394878109945499775664128 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) = N3.frac (-5105665495546228469170910946753141916179502427749391737167638408404290737409520236168998016028389635140478190854426508240008409835435499461699407777342722055) (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748394513446 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5105665495546228469170910946753141916179502427749391737167638408404290737409520236168998016028389635140478190854426508240008409835435499461699407777342722055 : Int) * 748394513446 + (1 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) * (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) = (-5105665495528494350908327150214930993455770088887764672466413018325402341998928907344053945914498803638729639778716714104461981179588350428767323817867251719 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 * 748394513446 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) / q11EdgeS002G025082P04LogDown)) = N3.frac (-5105665495528494350908327150214930993455770088887764672466413018325402341998928907344053945914498803638729639778716714104461981179588350428767323817867251719) (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5105665495528494350908327150214930993455770088887764672466413018325402341998928907344053945914498803638729639778716714104461981179588350428767323817867251719 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856) * (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Int) = (6338784788249783625564378826506523593554763423424774984662434611627882422475165384040149380091375812154922976091824601125936370961531890174383366173181860023110118255552333 : Int) * 13272116808520223277017822659150368819482984606978737168071236239845156931090612261048238647711476380541311291169093647235678883447456405614465803482726137856 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) / q11EdgeS002G025082P04LogDown)) + ((q11EdgeS002G025082P04LogK : Rat) * L2.hi)) = N3.frac (6338784788249783625564378826506523593554763423424774984662434611627882422475165384040149380091375812154922976091824601125936370961531890174383366173181860023110118255552333) (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101274406808 : Int) * 6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 ≤ (6338784777190956573063145335353678735057710408860285330686342119199134963044625507769081781952291431296208966545140985257594402787258062527334838993754753930071115070773427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3030220158629344766100564468543328356723728662802146900584097004488733798676361726502952607640847682922089229578785905661049162253490470399358673069801006905496164055908352 rfl
  have hInt115 : (6338784777190956573063145335353678735057710408860285330686342119199134963044625507769081781952291431296208966545140985257594402787258062527334838993754753930071115070773427 : Int) * 1099511627776 < ((1101274406808 : Int)+1) * 6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3298418303685367413568731156738181433450271413004822345360515612930107053627435166163024225565079393675749787893049062541388659824955157583003026741526993094503835944091647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogK : Rat) * L2.lo))) = N3.frac (1101274406808) 1099511627776 := root129_rdn_cert (1101274406808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101274408730 : Int)-1) * 6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 < (6338784788249783625564378826506523593554763423424774984662434611627882422475165384040149380091375812154922976091824601125936370961531890174383366173181860023110118255552333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5024667840962695726695413482050166375239438207578672379248333758192877888361702758396752063236710849203043012053993122289396032519837237397808775003075101258199206784401407 rfl
  have hInt119 : (6338784788249783625564378826506523593554763423424774984662434611627882422475165384040149380091375812154922976091824601125936370961531890174383366173181860023110118255552333 : Int) * 1099511627776 ≤ (1101274408730 : Int) * 6328638462314712179669295625281509790174000075806969245944612617418840852303796892665976833205927076597839017471834968202437822078445627982361699811328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1303970621352016452973882143231343414934561868228296866696278859225962963942094134269224769969216227394796005417841845913041789558608390584552924808252898741800793215598592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) / q11EdgeS002G025082P04LogDown)) + ((q11EdgeS002G025082P04LogK : Rat) * L2.hi))) = N3.frac (1101274408730) 1099511627776 := root129_rup_cert (1101274408730 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082P04LogPositive.lo = N3.frac (137659300851) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G025082P04LogPositive.hi = N3.frac (550637204365) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101274406808 : Int) * 137438953472 = (137659300851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogK : Rat) * L2.lo))) = q11EdgeS002G025082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101274408730 : Int) * 549755813888 = (550637204365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082P04LogY * q11EdgeS002G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P04LogY) * q11EdgeS002G025082P04LogP6) / ((1 : Rat) - (q11EdgeS002G025082P04LogY ^ 2))))) + ((q11EdgeS002G025082P04LogUp - q11EdgeS002G025082P04LogDown) / q11EdgeS002G025082P04LogDown)) + ((q11EdgeS002G025082P04LogK : Rat) * L2.hi))) = q11EdgeS002G025082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082P04LogValue : QI := ⟨((137659300851 : Rat) / 137438953472), ((550637204365 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P04LogValue_exact : logI q11EdgeS002G025082P04LogArgument = q11EdgeS002G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P04LogArgument q11EdgeS002G025082P04LogK q11EdgeS002G025082P04LogPositive q11EdgeS002G025082P04LogValue q11EdgeS002G025082P04LogK_exact q11EdgeS002G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04LogArgument = N3.frac (68964277891086443244457717501193537449269001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (68964277891086443244457717501193537449269001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68964277891086443244457717501193537449269000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P04LogPositive.lo = N3.frac (137659300851) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G025082P04LogPositive.hi = N3.frac (550637204365) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082P04LogValue.lo = N3.frac (137659300851) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G025082P04LogValue.hi = N3.frac (550637204365) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137659300851 : Int) * 137438953472 = (137659300851 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G025082P04LogPositive.lo = q11EdgeS002G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (550637204365 : Int) * 549755813888 = (550637204365 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082P04LogPositive.hi = q11EdgeS002G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P04AtanMagnitude : Rat := ((8252399951385206853251 : Rat) / 928532677650000000000)
def q11EdgeS002G025082P04AtanReduced : Rat := ((928532677650000000000 : Rat) / 8252399951385206853251)
def q11EdgeS002G025082P04AtanRatio : Rat := ((928532677650000000000 : Rat) / 8252399951385206853251)
def q11EdgeS002G025082P04AtanDown : Rat := ((123713402387 : Rat) / 1099511627776)
def q11EdgeS002G025082P04AtanUp : Rat := ((30928350597 : Rat) / 274877906944)
def q11EdgeS002G025082P04AtanIndex : Nat := 0
theorem q11EdgeS002G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P04AtanArgument = q11EdgeS002G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P04AtanArgument = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (0 : Int) * 928532677650000000000 ≤ (8252399951385206853251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8252399951385206853251 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P04AtanMagnitude = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8252399951385206853251 : Int) * 928532677650000000000 = (8252399951385206853251 : Int) * 928532677650000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P04AtanArgument = q11EdgeS002G025082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P04AtanMagnitude = q11EdgeS002G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P04AtanMagnitude = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt5 : (1 : Int) * 928532677650000000000 < (8252399951385206853251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7323867273735206853250 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (928532677650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 928532677650000000000 * (8252399951385206853251 : Int) = (928532677650000000000 : Int) * 1 * (8252399951385206853251 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P04AtanMagnitude) = N3.frac (928532677650000000000) (8252399951385206853251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P04AtanReduced = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hInt14 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (928532677650000000000 : Int) * 8252399951385206853251 = (928532677650000000000 : Int) * 8252399951385206853251 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P04AtanMagnitude) = q11EdgeS002G025082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P04AtanIndex_exact : atIdx q11EdgeS002G025082P04AtanReduced = q11EdgeS002G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P04AtanReduced = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8252399951385206853251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8252399951385206853250 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (928532677650000000000 : Int) * 8 < (1 : Int) * 8252399951385206853251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824138530185206853250 rfl
  have hBridge13 : q11EdgeS002G025082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P04AtanIndex]
theorem q11EdgeS002G025082P04AtanRatio_exact : (q11EdgeS002G025082P04AtanReduced - (q11EdgeS002G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P04AtanReduced * ((q11EdgeS002G025082P04AtanIndex : Rat) / 4)) = q11EdgeS002G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P04AtanReduced = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((928532677650000000000 : Int) * 1 - (0 : Int) * 8252399951385206853251) * (8252399951385206853251 : Int) = (928532677650000000000 : Int) * 8252399951385206853251 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P04AtanReduced - ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (928532677650000000000) (8252399951385206853251) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (928532677650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8252399951385206853251 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P04AtanReduced * ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P04AtanReduced * ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (928532677650000000000 : Int) * 1 * (8252399951385206853251 : Int) = (928532677650000000000 : Int) * 8252399951385206853251 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P04AtanReduced - ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P04AtanReduced * ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (928532677650000000000) (8252399951385206853251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P04AtanRatio = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hInt35 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8252399951385206853251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (928532677650000000000 : Int) * 8252399951385206853251 = (928532677650000000000 : Int) * 8252399951385206853251 := rfl
  have hBridge38 : ((q11EdgeS002G025082P04AtanReduced - ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P04AtanReduced * ((q11EdgeS002G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P04AtanDown_exact : rdn q11EdgeS002G025082P04AtanRatio = q11EdgeS002G025082P04AtanDown := by
  have hBridge1 : q11EdgeS002G025082P04AtanRatio = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hInt2 : 0 < (8252399951385206853251 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (123713402387 : Int) * 8252399951385206853251 ≤ (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1982060930928977889863 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 < ((123713402387 : Int)+1) * 8252399951385206853251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6270339020456228963387 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P04AtanRatio) = N3.frac (123713402387) 1099511627776 := root129_rdn_cert (123713402387 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123713402387 : Int) * 1099511627776 = (123713402387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P04AtanRatio) = q11EdgeS002G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P04AtanUp_exact : rup q11EdgeS002G025082P04AtanRatio = q11EdgeS002G025082P04AtanUp := by
  have hBridge1 : q11EdgeS002G025082P04AtanRatio = N3.frac (928532677650000000000) (8252399951385206853251) := rfl
  have hInt2 : 0 < (8252399951385206853251 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((123713402388 : Int)-1) * 8252399951385206853251 < (928532677650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982060930928977889862 rfl
  have hInt4 : (928532677650000000000 : Int) * 1099511627776 ≤ (123713402388 : Int) * 8252399951385206853251 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6270339020456228963388 rfl
  have hBridge5 : (rup q11EdgeS002G025082P04AtanRatio) = N3.frac (123713402388) 1099511627776 := root129_rup_cert (123713402388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P04AtanUp = N3.frac (30928350597) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (123713402388 : Int) * 274877906944 = (30928350597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P04AtanRatio) = q11EdgeS002G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P04AtanH0 : Rat := ((8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G025082P04AtanH1 : Rat := ((2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G025082P04AtanH2 : Rat := ((1213460607754164912070115000642290884888445172211807451823091906614562330013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G025082P04AtanH3 : Rat := ((143278717921218521873607966506852764899336621784879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G025082P04AtanH4 : Rat := ((13160438962389410926088015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P04AtanP1 : Rat := ((15305005930167777297769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G025082P04AtanP2 : Rat := ((234243206522470829974575990761986667692377361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G025082P04AtanP3 : Rat := ((3585093664927931423223993239278092174314366956254182778588011407609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G025082P04AtanP4 : Rat := ((54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G025082P04AtanP5 : Rat := ((839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G025082P04AtanP6 : Rat := ((12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G025082P04AtanH6_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 6 0 = q11EdgeS002G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P04AtanH5_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 5 1 = q11EdgeS002G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15305005930167777297769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH6)) = q11EdgeS002G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 5 0 q11EdgeS002G025082P04AtanH6 q11EdgeS002G025082P04AtanH5 q11EdgeS002G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7788baa898ddaa1d : q11EdgeS002G025082P04AtanH4 = N3.frac (13160438962389410926088015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanH4_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 4 2 = q11EdgeS002G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH4 = N3.frac (13160438962389410926088015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7788baa898ddaa1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15305005930167777297769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15305005930167777297769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH5) = N3.frac (-15305005930167777297769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15305005930167777297769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13160438962389410926088015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH5)) = N3.frac (13160438962389410926088015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13160438962389410926088015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13160438962389410926088015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH5)) = q11EdgeS002G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 4 1 q11EdgeS002G025082P04AtanH5 q11EdgeS002G025082P04AtanH4 q11EdgeS002G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1c0b3f9c0418803 : q11EdgeS002G025082P04AtanH3 = N3.frac (143278717921218521873607966506852764899336621784879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanH3_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 3 3 = q11EdgeS002G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH3 = N3.frac (143278717921218521873607966506852764899336621784879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c0b3f9c0418803
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH4 = N3.frac (13160438962389410926088015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7788baa898ddaa1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15305005930167777297769 : Int) * (13160438962389410926088015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-201420596362981004079547418865607720942957138535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH4) = N3.frac (-201420596362981004079547418865607720942957138535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-201420596362981004079547418865607720942957138535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143278717921218521873607966506852764899336621784879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH4)) = N3.frac (143278717921218521873607966506852764899336621784879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143278717921218521873607966506852764899336621784879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143278717921218521873607966506852764899336621784879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH4)) = q11EdgeS002G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 3 2 q11EdgeS002G025082P04AtanH4 q11EdgeS002G025082P04AtanH3 q11EdgeS002G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1d4318760a149b0b : q11EdgeS002G025082P04AtanH2 = N3.frac (1213460607754164912070115000642290884888445172211807451823091906614562330013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanH2_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 2 4 = q11EdgeS002G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH2 = N3.frac (1213460607754164912070115000642290884888445172211807451823091906614562330013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d4318760a149b0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH3 = N3.frac (143278717921218521873607966506852764899336621784879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1c0b3f9c0418803
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15305005930167777297769 : Int) * (143278717921218521873607966506852764899336621784879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2192881627451085666222033474510329316000233664599297231036238176244634951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH3) = N3.frac (-2192881627451085666222033474510329316000233664599297231036238176244634951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2192881627451085666222033474510329316000233664599297231036238176244634951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213460607754164912070115000642290884888445172211807451823091906614562330013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH3)) = N3.frac (1213460607754164912070115000642290884888445172211807451823091906614562330013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213460607754164912070115000642290884888445172211807451823091906614562330013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213460607754164912070115000642290884888445172211807451823091906614562330013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH3)) = q11EdgeS002G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 2 3 q11EdgeS002G025082P04AtanH3 q11EdgeS002G025082P04AtanH2 q11EdgeS002G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f38d419ae518dde8 : q11EdgeS002G025082P04AtanH1 = N3.frac (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanH1_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 1 5 = q11EdgeS002G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH1 = N3.frac (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f38d419ae518dde8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH2 = N3.frac (1213460607754164912070115000642290884888445172211807451823091906614562330013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d4318760a149b0b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15305005930167777297769 : Int) * (1213460607754164912070115000642290884888445172211807451823091906614562330013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18572021797702489103149160897414535188671436013229827434176221844853098697929907341844201546640997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH2) = N3.frac (-18572021797702489103149160897414535188671436013229827434176221844853098697929907341844201546640997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18572021797702489103149160897414535188671436013229827434176221844853098697929907341844201546640997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH2)) = N3.frac (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH2)) = q11EdgeS002G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 1 4 q11EdgeS002G025082P04AtanH2 q11EdgeS002G025082P04AtanH1 q11EdgeS002G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2bf217698c4c8be6 : q11EdgeS002G025082P04AtanH0 = N3.frac (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanH0_exact : hsum (-q11EdgeS002G025082P04AtanDown ^ 2) 0 6 = q11EdgeS002G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge8 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (-15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P04AtanH0 = N3.frac (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf217698c4c8be6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P04AtanH1 = N3.frac (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f38d419ae518dde8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15305005930167777297769 : Int) * (2448493004690948656063100909728418157177452287308704121854656835189810684578709927934677008865104283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37474199956769288538304636684069223833705578921629887982581548051773011623431467023651404225212056457080597044042128244627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH1) = N3.frac (-37474199956769288538304636684069223833705578921629887982581548051773011623431467023651404225212056457080597044042128244627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37474199956769288538304636684069223833705578921629887982581548051773011623431467023651404225212056457080597044042128244627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH1)) = N3.frac (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P04AtanDown ^ 2)) * q11EdgeS002G025082P04AtanH1)) = q11EdgeS002G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P04AtanDown ^ 2) 0 5 q11EdgeS002G025082P04AtanH1 q11EdgeS002G025082P04AtanH0 q11EdgeS002G025082P04AtanH1_exact hBridge33
theorem q11EdgeS002G025082P04AtanP0_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62f5b320ec45cf35 : q11EdgeS002G025082P04AtanP1 = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP1_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP1 = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f5b320ec45cf35
  have hBridge2 : q11EdgeS002G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP0 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15305005930167777297769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15305005930167777297769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP0 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 0 q11EdgeS002G025082P04AtanP0 q11EdgeS002G025082P04AtanP1 q11EdgeS002G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c85197181e26649 : q11EdgeS002G025082P04AtanP2 = N3.frac (234243206522470829974575990761986667692377361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP2_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP2 = N3.frac (234243206522470829974575990761986667692377361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c85197181e26649
  have hBridge2 : q11EdgeS002G025082P04AtanP1 = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62f5b320ec45cf35
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15305005930167777297769 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (234243206522470829974575990761986667692377361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP1 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (234243206522470829974575990761986667692377361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234243206522470829974575990761986667692377361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (234243206522470829974575990761986667692377361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP1 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 1 q11EdgeS002G025082P04AtanP1 q11EdgeS002G025082P04AtanP2 q11EdgeS002G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c341cd7b365c5060 : q11EdgeS002G025082P04AtanP3 = N3.frac (3585093664927931423223993239278092174314366956254182778588011407609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP3_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP3 = N3.frac (3585093664927931423223993239278092174314366956254182778588011407609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c341cd7b365c5060
  have hBridge2 : q11EdgeS002G025082P04AtanP2 = N3.frac (234243206522470829974575990761986667692377361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c85197181e26649
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234243206522470829974575990761986667692377361 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3585093664927931423223993239278092174314366956254182778588011407609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP2 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (3585093664927931423223993239278092174314366956254182778588011407609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3585093664927931423223993239278092174314366956254182778588011407609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3585093664927931423223993239278092174314366956254182778588011407609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP2 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 2 q11EdgeS002G025082P04AtanP2 q11EdgeS002G025082P04AtanP3 q11EdgeS002G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9b98b52194f3a23 : q11EdgeS002G025082P04AtanP4 = N3.frac (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP4_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP4 = N3.frac (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9b98b52194f3a23
  have hBridge2 : q11EdgeS002G025082P04AtanP3 = N3.frac (3585093664927931423223993239278092174314366956254182778588011407609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c341cd7b365c5060
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3585093664927931423223993239278092174314366956254182778588011407609 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP3 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP3 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 3 q11EdgeS002G025082P04AtanP3 q11EdgeS002G025082P04AtanP4 q11EdgeS002G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5704e4138ce2165f : q11EdgeS002G025082P04AtanP5 = N3.frac (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP5_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP5 = N3.frac (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5704e4138ce2165f
  have hBridge2 : q11EdgeS002G025082P04AtanP4 = N3.frac (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d9b98b52194f3a23
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54869879801928920782426925307750573522659583286994488211827583841258304708677984025324321 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP4 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP4 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 4 q11EdgeS002G025082P04AtanP4 q11EdgeS002G025082P04AtanP5 q11EdgeS002G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c653096f609f1095 : q11EdgeS002G025082P04AtanP6 = N3.frac (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanP6_exact : (q11EdgeS002G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P04AtanP6 = N3.frac (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c653096f609f1095
  have hBridge2 : q11EdgeS002G025082P04AtanP5 = N3.frac (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5704e4138ce2165f
  have hBridge3 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (123713402387 : Int) * (123713402387 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15305005930167777297769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P04AtanDown ^ 2) = (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanDown) := pow_two q11EdgeS002G025082P04AtanDown
  have hBridge10 : (q11EdgeS002G025082P04AtanDown ^ 2) = N3.frac (15305005930167777297769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (839783835756115278175621798909475657435047501516271318133299796861808089109886075384786004002374993841214739849 : Int) * (15305005930167777297769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P04AtanP5 * (q11EdgeS002G025082P04AtanDown ^ 2)) = N3.frac (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P04AtanP5 * (q11EdgeS002G025082P04AtanDown ^ 2)) = q11EdgeS002G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P04AtanDown ^ 2) 5 q11EdgeS002G025082P04AtanP5 q11EdgeS002G025082P04AtanP6 q11EdgeS002G025082P04AtanP5_exact hBridge19
def q11EdgeS002G025082P04AtanSeries : QI := ⟨((17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Rat) / (45045 * 2 ^ 520)), ((17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G025082P04AtanShifted : QI := ⟨((17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Rat) / (45045 * 2 ^ 520)), ((17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G025082P04AtanPositive : QI := ⟨((4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G025082P04AtanValue : QI := ⟨((801956782191 : Rat) / 549755813888), ((50122298887 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_e3be8b2069295dcc : q11EdgeS002G025082P04AtanSeries.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dcddac20f1ec51d9 : q11EdgeS002G025082P04AtanSeries.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanSeries_exact : atser q11EdgeS002G025082P04AtanRatio = q11EdgeS002G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P04AtanRatio q11EdgeS002G025082P04AtanDown q11EdgeS002G025082P04AtanUp q11EdgeS002G025082P04AtanH0 q11EdgeS002G025082P04AtanP6 q11EdgeS002G025082P04AtanSeries
    q11EdgeS002G025082P04AtanDown_exact q11EdgeS002G025082P04AtanUp_exact q11EdgeS002G025082P04AtanH0_exact q11EdgeS002G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04AtanDown = N3.frac (123713402387) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G025082P04AtanUp = N3.frac (30928350597) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G025082P04AtanH0 = N3.frac (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2bf217698c4c8be6
  have hBridge7 : q11EdgeS002G025082P04AtanP6 = N3.frac (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c653096f609f1095
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (123713402387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123713402387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (123713402387 : Int) * (8910021627614368974619455294306366920718724993231629583975653122361570998664923272368069744890465529468323893841527936303213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1102289090893929099820185263023281080918941752333258442218113381937849980663303092576951810720114599286867760049263616794781095109969431 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) = N3.frac (1102289090893929099820185263023281080918941752333258442218113381937849980663303092576951810720114599286867760049263616794781095109969431) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (123713402387 : Int) * (12852896586306387028914737956035954035866413137391353518957624853378812963601405592898899065268853037469355166917249331082317543096881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) = N3.frac (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat)) = N3.frac (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1102289090893929099820185263023281080918941752333258442218113381937849980663303092576951810720114599286867760049263616794781095109969431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) - ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat))) = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1102289090893929099820185263023281080918941752333258442218113381937849980663303092576951810720114599286867760049263616794781095109969431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1590075567220220732576286380669737897078578198644479633385373076287844964706432674793093809870903792162413523946251216827393336429653653277654947 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17323614654601209885413907597402352096468485582864455695288194441094235855470203441713909835109055770705025919566622420247460239228192886662090314003658044167483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) + ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat))) = N3.frac (17323614654601209885413907597402352096468485582864455695288194441094235855470203441713909835109055770705025919566622420247460239228192886662090314003658044167483) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30928350597 : Int) * 1099511627776 - (123713402387 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G025082P04AtanUp - q11EdgeS002G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17323614654601209885413907597402352096468485582864455695288194441094235855470203441713909835109055770705025919566622420247460239228192886662090314003658044167483 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) + ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P04AtanUp - q11EdgeS002G025082P04AtanDown)) = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P04AtanSeries.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3be8b2069295dcc
  have hBridge52 : q11EdgeS002G025082P04AtanSeries.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcddac20f1ec51d9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) - ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat))) = q11EdgeS002G025082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanH0) + ((q11EdgeS002G025082P04AtanDown * q11EdgeS002G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P04AtanUp - q11EdgeS002G025082P04AtanDown)) = q11EdgeS002G025082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_89a825742bcec847 : q11EdgeS002G025082P04AtanShifted.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d730ae49fc75e4b9 : q11EdgeS002G025082P04AtanShifted.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanShifted_exact : atanS q11EdgeS002G025082P04AtanReduced = q11EdgeS002G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P04AtanReduced q11EdgeS002G025082P04AtanRatio q11EdgeS002G025082P04AtanIndex q11EdgeS002G025082P04AtanSeries q11EdgeS002G025082P04AtanShifted
    q11EdgeS002G025082P04AtanIndex_exact q11EdgeS002G025082P04AtanRatio_exact q11EdgeS002G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04AtanSeries.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3be8b2069295dcc
  have hBridge5 : q11EdgeS002G025082P04AtanSeries.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dcddac20f1ec51d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P04AtanSeries.lo) = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P04AtanSeries.hi) = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P04AtanShifted.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89a825742bcec847
  have hBridge17 : q11EdgeS002G025082P04AtanShifted.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d730ae49fc75e4b9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P04AtanSeries.lo) = q11EdgeS002G025082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P04AtanSeries.hi) = q11EdgeS002G025082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f24f512be94c0ec6 : q11EdgeS002G025082P04AtanPositive.lo = N3.frac (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6acdcfd25c26d62a : q11EdgeS002G025082P04AtanPositive.hi = N3.frac (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P04AtanPositive_exact : atanP q11EdgeS002G025082P04AtanMagnitude = q11EdgeS002G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P04AtanMagnitude q11EdgeS002G025082P04AtanReduced q11EdgeS002G025082P04AtanShifted q11EdgeS002G025082P04AtanPositive
    q11EdgeS002G025082P04AtanReduced_exact q11EdgeS002G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04AtanMagnitude = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (1 : Int) * 928532677650000000000 < (8252399951385206853251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7323867273735206853250 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P04AtanShifted.lo = N3.frac (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89a825742bcec847
  have hBridge24 : q11EdgeS002G025082P04AtanShifted.hi = N3.frac (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d730ae49fc75e4b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17323614654741829048862891467464936143684518759106901298624538066584686580716528311689046177467374959117520915407516824359824000556518340726563854815279885145403 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P04AtanShifted.hi) = N3.frac (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17323614654590190661733071467725598431850444299237701148371588197234875220051528676108494256672739630602620556286936894526512718295579050840632814186443895384773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P04AtanShifted.lo) = N3.frac (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P04AtanPositive.lo = N3.frac (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f24f512be94c0ec6
  have hBridge46 : q11EdgeS002G025082P04AtanPositive.hi = N3.frac (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acdcfd25c26d62a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P04AtanShifted.hi) = q11EdgeS002G025082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P04AtanShifted.lo) = q11EdgeS002G025082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P04AtanValue_exact : atanI q11EdgeS002G025082P04AtanArgument = q11EdgeS002G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P04AtanArgument q11EdgeS002G025082P04AtanMagnitude q11EdgeS002G025082P04AtanPositive q11EdgeS002G025082P04AtanValue
    q11EdgeS002G025082P04AtanMagnitude_exact q11EdgeS002G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04AtanArgument = N3.frac (8252399951385206853251) (928532677650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (928532677650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928532677649999999999 rfl
  have hInt7 : (0 : Int) * 928532677650000000000 ≤ (8252399951385206853251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8252399951385206853251 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P04AtanPositive.lo = N3.frac (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f24f512be94c0ec6
  have hBridge10 : q11EdgeS002G025082P04AtanPositive.hi = N3.frac (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6acdcfd25c26d62a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1603913564382 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111979349232445673004884437491968711716165102275525808249337485850077839966966278487591106908392958532297087262310318298229563985943227442046773203208648640112748749737951232 rfl
  have hInt13 : (4301852868421175217429551392590731513596493733671339739322907530653876790427155473502505678647731701576374349204401612069762823061800424118221828331893950492030819548235843057 : Int) * 1099511627776 < ((1603913564382 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2837018249421188537689998160380015364515807717004671260596159707667729097214005028006746919268014096644936726468208549673974262436244923159696897302060189759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P04AtanPositive.lo) = N3.frac (1603913564382) 1099511627776 := root129_rdn_cert (1603913564382 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1603913564384 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 343069235251859933259379935198570418417524844650912518983583017787406841820269095684137454870484099103468776455130666045915171858348921566328897042098153145878453218101428223 rfl
  have hInt17 : (4301852868424067490148035928308520133560377586889528092745696229843772407742074633427548477692054742933120109295316681285645926682854356842442799258225548398371866697148905999 : Int) * 1099511627776 ≤ (1603913564384 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2605928363401774277435502662673413657814447974629284549861914175730400095360702210810200571305922956073765037275388201926288654563839229035414773463170685254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G025082P04AtanPositive.hi) = N3.frac (1603913564384) 1099511627776 := root129_rup_cert (1603913564384 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P04AtanValue.lo = N3.frac (801956782191) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G025082P04AtanValue.hi = N3.frac (50122298887) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1603913564382 : Int) * 549755813888 = (801956782191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P04AtanPositive.lo) = q11EdgeS002G025082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1603913564384 : Int) * 34359738368 = (50122298887 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P04AtanPositive.hi) = q11EdgeS002G025082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P04 : EV := ⟨⟨((-151019104775 : Rat) / 274877906944), ((-604076417523 : Rat) / 1099511627776)⟩, ⟨((137659300851 : Rat) / 274877906944), ((550637204365 : Rat) / 1099511627776)⟩, ⟨((801956782191 : Rat) / 549755813888), ((50122298887 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G025082P04AtU_exact : edge q11EdgeS002G025082P04U q11EdgeS002G025082Y = q11EdgeS002G025082P04 := by
  refine q11Edge082_exact q11EdgeS002G025082P04U q11EdgeS002G025082Y q11EdgeS002G025082P04LogArgument q11EdgeS002G025082P04AtanArgument q11EdgeS002G025082P04LogValue q11EdgeS002G025082P04AtanValue q11EdgeS002G025082P04
    q11EdgeS002G025082P04LogArgument_exact q11EdgeS002G025082P04AtanArgument_exact q11EdgeS002G025082P04LogValue_exact q11EdgeS002G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P04U = N3.frac (8252399951385206853251) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (8252399951385206853251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8252399951385206853251 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P04LogValue.lo = N3.frac (137659300851) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G025082P04LogValue.hi = N3.frac (550637204365) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (137659300851 : Int) * (274877906944 : Int) = (137659300851 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) = N3.frac (137659300851) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (550637204365 : Int) * (1099511627776 : Int) = (550637204365 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) = N3.frac (550637204365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P04AtanValue.lo = N3.frac (801956782191) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G025082P04AtanValue.hi = N3.frac (50122298887) (34359738368) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((137659300851 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137218606093 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-137218606093) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8252399951385206853251 : Int) * (-137218606093 : Int) * (1383427969966250818366896865280000 : Int) = (-1132382818251019048903573025458343 : Int) * 5032881635875131245000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1132382818251019048903573025458343) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (801956782191 : Int) * (18878656795390977324875776 : Int) = (5080807030072237061484375 : Int) * 4395529812991381 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.lo) = N3.frac (5080807030072237061484375) (18878656795390977324875776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (18878656795390977324875776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383427969966250818366896865280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1132382818251019048903573025458343 : Int) * 18878656795390977324875776 + (5080807030072237061484375 : Int) * 1383427969966250818366896865280000) * (1383427969966250818366896865280000 : Int) = (-760061279087325517037998025458343 : Int) * 1383427969966250818366896865280000 * 18878656795390977324875776 := rfl
  have hBridge57 : ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.lo)) = N3.frac (-760061279087325517037998025458343) (1383427969966250818366896865280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((550637204365 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548874423411 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548874423411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8252399951385206853251 : Int) * (-548874423411 : Int) * (5533711879865003273467587461120000 : Int) = (-4529531265073519842333108315859161 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4529531265073519842333108315859161) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179916049711936082804736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (50122298887 : Int) * (1179916049711936082804736 : Int) = (317550439379910785859375 : Int) * 4395529812991381 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.hi) = N3.frac (317550439379910785859375) (1179916049711936082804736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179916049711936082804736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4529531265073519842333108315859161 : Int) * 1179916049711936082804736 + (317550439379910785859375 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-3040245108416888649515508315859161 : Int) * 5533711879865003273467587461120000 * 1179916049711936082804736 := rfl
  have hBridge77 : ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.hi)) = N3.frac (-3040245108416888649515508315859161) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383427969966250818366896865280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604076419100 : Int) * 1383427969966250818366896865280000 ≤ (-760061279087325517037998025458343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181235322689537341380918438264832 rfl
  have hInt80 : (-760061279087325517037998025458343 : Int) * 1099511627776 < ((-604076419100 : Int)+1) * 1383427969966250818366896865280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202192647276713476985978427015167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.lo))) = N3.frac (-604076419100) 1099511627776 := root129_rdn_cert (-604076419100 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604076417523 : Int)-1) * 5533711879865003273467587461120000 < (-3040245108416888649515508315859161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5375808740698212318141769595224063 rfl
  have hInt84 : (-3040245108416888649515508315859161 : Int) * 1099511627776 ≤ (-604076417523 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157903139166790955325817865895936 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.hi))) = N3.frac (-604076417523) 1099511627776 := root129_rup_cert (-604076417523 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P04.g.lo = N3.frac (-151019104775) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604076419100 : Int) * 274877906944 = (-151019104775 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.lo))) = q11EdgeS002G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P04.g.hi = N3.frac (-604076417523) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604076417523 : Int) * 1099511627776 = (-604076417523 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P04AtanValue.hi))) = q11EdgeS002G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P04.l.lo = N3.frac (137659300851) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (137659300851 : Int) * 274877906944 = (137659300851 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.lo) = q11EdgeS002G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P04.l.hi = N3.frac (550637204365) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (550637204365 : Int) * 1099511627776 = (550637204365 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P04LogValue.hi) = q11EdgeS002G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P04.a.lo = N3.frac (801956782191) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (801956782191 : Int) * 549755813888 = (801956782191 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G025082P04AtanValue.lo = q11EdgeS002G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P04.a.hi = N3.frac (50122298887) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50122298887 : Int) * 34359738368 = (50122298887 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G025082P04AtanValue.hi = q11EdgeS002G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P04_exact : edge (q11EdgeS002G025082X - pinnedEdge 4) q11EdgeS002G025082Y = q11EdgeS002G025082P04 := by
  rw [q11EdgeS002G025082P04U_exact]
  exact q11EdgeS002G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
