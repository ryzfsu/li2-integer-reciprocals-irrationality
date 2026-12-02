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
def q11EdgeS002G025082P06U : Rat := ((6994179542416424042001 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082P06LogArgument : Rat := ((49780720405020297604416594869840450612084001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082P06AtanArgument : Rat := ((2331393180805474680667 : Rat) / 309510892550000000000)
theorem q11EdgeS002G025082P06U_exact : q11EdgeS002G025082X - pinnedEdge 6 = q11EdgeS002G025082P06U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (32 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (6994179542416424042001 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 6) = N3.frac (6994179542416424042001) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P06U = N3.frac (6994179542416424042001) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6994179542416424042001 : Int) * 5032881635875131245000 = (6994179542416424042001 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 6) = q11EdgeS002G025082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P06LogArgument_exact : q11EdgeS002G025082P06U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P06LogArgument := by
  have hBridge1 : q11EdgeS002G025082P06U = N3.frac (6994179542416424042001) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6994179542416424042001 : Int) * (6994179542416424042001 : Int) * (25329897560729137168116225845975250025000000 : Int) = (48918547471556418794894094869840450612084001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082P06U * q11EdgeS002G025082P06U) = N3.frac (48918547471556418794894094869840450612084001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06U ^ 2) = (q11EdgeS002G025082P06U * q11EdgeS002G025082P06U) := pow_two q11EdgeS002G025082P06U
  have hBridge8 : (q11EdgeS002G025082P06U ^ 2) = N3.frac (48918547471556418794894094869840450612084001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((48918547471556418794894094869840450612084001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P06U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P06LogArgument = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 = (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P06U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P06AtanArgument_exact : q11EdgeS002G025082P06U / q11EdgeS002G025082Y = q11EdgeS002G025082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P06U = N3.frac (6994179542416424042001) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6994179542416424042001 : Int) * 4395529812991381 * (309510892550000000000 : Int) = (2331393180805474680667 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P06U / q11EdgeS002G025082Y) = N3.frac (2331393180805474680667) (309510892550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P06AtanArgument = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hInt10 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2331393180805474680667 : Int) * 309510892550000000000 = (2331393180805474680667 : Int) * 309510892550000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P06U / q11EdgeS002G025082Y) = q11EdgeS002G025082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P06LogK : Int := 1
def q11EdgeS002G025082P06LogDown : Rat := ((270108084691 : Rat) / 274877906944)
def q11EdgeS002G025082P06LogUp : Rat := ((1080432338765 : Rat) / 1099511627776)
def q11EdgeS002G025082P06LogY : Rat := ((-4769822253 : Rat) / 544985991635)
theorem q11EdgeS002G025082P06LogK_exact : logRed q11EdgeS002G025082P06LogArgument = q11EdgeS002G025082P06LogK := by
  have hBridge1 : q11EdgeS002G025082P06LogArgument = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8265299573389999434725372437093959368916001 : Int) * 49780720405020297604416594869840450612084001 + (-16243751722255965670551584837544859480549637 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P06LogArgument.num = (49780720405020297604416594869840450612084001 : Int) ∧ q11EdgeS002G025082P06LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (8265299573389999434725372437093959368916001) (-16243751722255965670551584837544859480549637) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49780720405020297604416594869840450612084001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49780720405020297604416594869840450612084001 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49780720405020297604416594869840450612084001 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (49780720405020297604416594869840450612084001 : Int) * 1 * (50659795121458274336232451691950500050000000 : Int) = (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P06LogArgument / pow2z (1 : Int)) = N3.frac (49780720405020297604416594869840450612084001) (50659795121458274336232451691950500050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50659795121458274336232451691950500050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50659795121458274336232451691950500049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49780720405020297604416594869840450612084001 : Int) * 3 ≤ (4 : Int) * 50659795121458274336232451691950500050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53297019270772204531680022158280648363747997 rfl
  have hBridge42 : (q11EdgeS002G025082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50659795121458274336232451691950500050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50659795121458274336232451691950500049999999 rfl
  have hInt45 : (2 : Int) * 50659795121458274336232451691950500050000000 ≤ (49780720405020297604416594869840450612084001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48022570972144344140784881225620351736252003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49780720405020297604416594869840450612084001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G025082P06LogDown_exact : rdn (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK) = q11EdgeS002G025082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogArgument = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50659795121458274336232451691950500050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49780720405020297604416594869840450612084001 : Int) * 1 * (50659795121458274336232451691950500050000000 : Int) = (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK) = N3.frac (49780720405020297604416594869840450612084001) (50659795121458274336232451691950500050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50659795121458274336232451691950500050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080432338764 : Int) * 50659795121458274336232451691950500050000000 ≤ (49780720405020297604416594869840450612084001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3564638016896066277677059961016536956811776 rfl
  have hInt18 : (49780720405020297604416594869840450612084001 : Int) * 1099511627776 < ((1080432338764 : Int)+1) * 50659795121458274336232451691950500050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47095157104562208058555391730933963093188223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK)) = N3.frac (1080432338764) 1099511627776 := root129_rdn_cert (1080432338764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P06LogDown = N3.frac (270108084691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080432338764 : Int) * 274877906944 = (270108084691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK)) = q11EdgeS002G025082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P06LogUp_exact : rup (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK) = q11EdgeS002G025082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G025082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogArgument = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50659795121458274336232451691950500050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49780720405020297604416594869840450612084001 : Int) * 1 * (50659795121458274336232451691950500050000000 : Int) = (49780720405020297604416594869840450612084001 : Int) * 25329897560729137168116225845975250025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK) = N3.frac (49780720405020297604416594869840450612084001) (50659795121458274336232451691950500050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50659795121458274336232451691950500050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080432338765 : Int)-1) * 50659795121458274336232451691950500050000000 < (49780720405020297604416594869840450612084001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3564638016896066277677059961016536956811775 rfl
  have hInt18 : (49780720405020297604416594869840450612084001 : Int) * 1099511627776 ≤ (1080432338765 : Int) * 50659795121458274336232451691950500050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47095157104562208058555391730933963093188224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK)) = N3.frac (1080432338765) 1099511627776 := root129_rup_cert (1080432338765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P06LogUp = N3.frac (1080432338765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080432338765 : Int) * 1099511627776 = (1080432338765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P06LogArgument / pow2z q11EdgeS002G025082P06LogK)) = q11EdgeS002G025082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P06LogY_exact : logCoordinate q11EdgeS002G025082P06LogDown = q11EdgeS002G025082P06LogY := by
  have hBridge1 : q11EdgeS002G025082P06LogDown = N3.frac (270108084691) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270108084691 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4769822253 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P06LogDown - (1 : Rat)) = N3.frac (-4769822253) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270108084691 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (544985991635 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P06LogDown + (1 : Rat)) = N3.frac (544985991635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4769822253 : Int) * 274877906944 * (544985991635 : Int) = (-4769822253 : Int) * 274877906944 * (544985991635 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P06LogDown - (1 : Rat)) / (q11EdgeS002G025082P06LogDown + (1 : Rat))) = N3.frac (-4769822253) (544985991635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P06LogDown = ((q11EdgeS002G025082P06LogDown - (1 : Rat)) / (q11EdgeS002G025082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P06LogDown = N3.frac (-4769822253) (544985991635) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt23 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4769822253 : Int) * 544985991635 = (-4769822253 : Int) * 544985991635 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P06LogDown = q11EdgeS002G025082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P06LogH0 : Rat := ((25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324 : Rat) / 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875)
def q11EdgeS002G025082P06LogH1 : Rat := ((85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483 : Rat) / 256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625)
def q11EdgeS002G025082P06LogH2 : Rat := ((57644580052254261471382172260547331315169094129621600136789739571785504 : Rat) / 288207130094980512534383134363424528846623666880705462851497836093421875)
def q11EdgeS002G025082P06LogH3 : Rat := ((970420400235453709157224813544674982690655641767 : Rat) / 6792538087354569916927422848105859837883701348125)
def q11EdgeS002G025082P06LogH4 : Rat := ((3267311802701154115669556 : Rat) / 29403963376760044707349275)
def q11EdgeS002G025082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P06LogP1 : Rat := ((22751204325213996009 : Rat) / 297009731078384289973225)
def q11EdgeS002G025082P06LogP2 : Rat := ((517617298247636039476032872141867928081 : Rat) / 88214780355254154765291205819556621271216900625)
def q11EdgeS002G025082P06LogP3 : Rat := ((11776416914697200018367346620648675104726403168739433028729 : Rat) / 26200648190452773866762103123947684440602151534609587531954348735765625)
def q11EdgeS002G025082P06LogP4 : Rat := ((267927667445182199343334550121881610220909625177867400836302266281995788342561 : Rat) / 7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625)
def q11EdgeS002G025082P06LogP5 : Rat := ((6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049 : Rat) / 2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625)
def q11EdgeS002G025082P06LogP6 : Rat := ((138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441 : Rat) / 686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625)
theorem q11EdgeS002G025082P06LogH6_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 6 0 = q11EdgeS002G025082P06LogH6 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P06LogH5_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 5 1 = q11EdgeS002G025082P06LogH5 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297009731078384289973225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH6)) = q11EdgeS002G025082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 5 0 q11EdgeS002G025082P06LogH6 q11EdgeS002G025082P06LogH5 q11EdgeS002G025082P06LogH6_exact hBridge32
theorem q11EdgeS002G025082P06LogH4_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 4 2 = q11EdgeS002G025082P06LogH4 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH4 = N3.frac (3267311802701154115669556) (29403963376760044707349275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3267107041862227189705475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (1 : Int) * (3267107041862227189705475 : Int) = (22751204325213996009 : Int) * 297009731078384289973225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH5) = N3.frac (22751204325213996009) (3267107041862227189705475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3267107041862227189705475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29403963376760044707349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3267107041862227189705475 + (22751204325213996009 : Int) * 9) * (29403963376760044707349275 : Int) = (3267311802701154115669556 : Int) * 9 * 3267107041862227189705475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH5)) = N3.frac (3267311802701154115669556) (29403963376760044707349275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29403963376760044707349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29403963376760044707349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3267311802701154115669556 : Int) * 29403963376760044707349275 = (3267311802701154115669556 : Int) * 29403963376760044707349275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH5)) = q11EdgeS002G025082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 4 1 q11EdgeS002G025082P06LogH5 q11EdgeS002G025082P06LogH4 q11EdgeS002G025082P06LogH5_exact hBridge32
theorem q11EdgeS002G025082P06LogH3_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 3 3 = q11EdgeS002G025082P06LogH3 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH3 = N3.frac (970420400235453709157224813544674982690655641767) (6792538087354569916927422848105859837883701348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH4 = N3.frac (3267311802701154115669556) (29403963376760044707349275) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29403963376760044707349275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (970362583907795702418203264015122833983385906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (3267311802701154115669556 : Int) * (970362583907795702418203264015122833983385906875 : Int) = (8259475379715248431649932793164101038533556 : Int) * 297009731078384289973225 * 29403963376760044707349275 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH4) = N3.frac (8259475379715248431649932793164101038533556) (970362583907795702418203264015122833983385906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (970362583907795702418203264015122833983385906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6792538087354569916927422848105859837883701348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 970362583907795702418203264015122833983385906875 + (8259475379715248431649932793164101038533556 : Int) * 7) * (6792538087354569916927422848105859837883701348125 : Int) = (970420400235453709157224813544674982690655641767 : Int) * 7 * 970362583907795702418203264015122833983385906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH4)) = N3.frac (970420400235453709157224813544674982690655641767) (6792538087354569916927422848105859837883701348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6792538087354569916927422848105859837883701348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6792538087354569916927422848105859837883701348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (970420400235453709157224813544674982690655641767 : Int) * 6792538087354569916927422848105859837883701348125 = (970420400235453709157224813544674982690655641767 : Int) * 6792538087354569916927422848105859837883701348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH4)) = q11EdgeS002G025082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 3 2 q11EdgeS002G025082P06LogH4 q11EdgeS002G025082P06LogH3 q11EdgeS002G025082P06LogH4_exact hBridge32
theorem q11EdgeS002G025082P06LogH2_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 2 4 = q11EdgeS002G025082P06LogH2 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH2 = N3.frac (57644580052254261471382172260547331315169094129621600136789739571785504) (288207130094980512534383134363424528846623666880705462851497836093421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH3 = N3.frac (970420400235453709157224813544674982690655641767) (6792538087354569916927422848105859837883701348125) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6792538087354569916927422848105859837883701348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (970420400235453709157224813544674982690655641767 : Int) * (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) = (3154033258158964505545387862425545844360753480507566490172353101129 : Int) * 297009731078384289973225 * 6792538087354569916927422848105859837883701348125 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH3) = N3.frac (3154033258158964505545387862425545844360753480507566490172353101129) (288207130094980512534383134363424528846623666880705462851497836093421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288207130094980512534383134363424528846623666880705462851497836093421875 + (3154033258158964505545387862425545844360753480507566490172353101129 : Int) * 5) * (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) = (57644580052254261471382172260547331315169094129621600136789739571785504 : Int) * 5 * 288207130094980512534383134363424528846623666880705462851497836093421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH3)) = N3.frac (57644580052254261471382172260547331315169094129621600136789739571785504) (288207130094980512534383134363424528846623666880705462851497836093421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57644580052254261471382172260547331315169094129621600136789739571785504 : Int) * 288207130094980512534383134363424528846623666880705462851497836093421875 = (57644580052254261471382172260547331315169094129621600136789739571785504 : Int) * 288207130094980512534383134363424528846623666880705462851497836093421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH3)) = q11EdgeS002G025082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 2 3 q11EdgeS002G025082P06LogH3 q11EdgeS002G025082P06LogH2 q11EdgeS002G025082P06LogH3_exact hBridge32
theorem q11EdgeS002G025082P06LogH1_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 1 5 = q11EdgeS002G025082P06LogH1 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH1 = N3.frac (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483) (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH2 = N3.frac (57644580052254261471382172260547331315169094129621600136789739571785504) (288207130094980512534383134363424528846623666880705462851497836093421875) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (288207130094980512534383134363424528846623666880705462851497836093421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (57644580052254261471382172260547331315169094129621600136789739571785504 : Int) * (85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875 : Int) = (1311483619009991589659054364670177723662390669525225966949435665670696864917616266860053536 : Int) * 297009731078384289973225 * 288207130094980512534383134363424528846623666880705462851497836093421875 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH2) = N3.frac (1311483619009991589659054364670177723662390669525225966949435665670696864917616266860053536) (85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875 + (1311483619009991589659054364670177723662390669525225966949435665670696864917616266860053536 : Int) * 3) * (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 : Int) = (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483 : Int) * 3 * 85600322204383077735795197118768194903480960798118361877526128969194466514136017780942379296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH2)) = N3.frac (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483) (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483 : Int) * 256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 = (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483 : Int) * 256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH2)) = q11EdgeS002G025082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 1 4 q11EdgeS002G025082P06LogH2 q11EdgeS002G025082P06LogH1 q11EdgeS002G025082P06LogH2_exact hBridge32
theorem q11EdgeS002G025082P06LogH0_exact : hsum (q11EdgeS002G025082P06LogY ^ 2) 0 6 = q11EdgeS002G025082P06LogH0 := by
  have hBridge1 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt2 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge6 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge8 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P06LogH0 = N3.frac (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324) (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P06LogH1 = N3.frac (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483) (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625) := rfl
  have hInt19 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (22751204325213996009 : Int) * (85604256655240107710564174281862205436651947970126937555426977276191478604730770629742959457483 : Int) * (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) = (649199978090475913911895520699449345939697755076336190565905996162672625662711447117737422093882097744575055728449 : Int) * 297009731078384289973225 * 256800966613149233207385591356304584710442882394355085632578386907583399542408053342827137890625 := rfl
  have hBridge23 : ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH1) = N3.frac (649199978090475913911895520699449345939697755076336190565905996162672625662711447117737422093882097744575055728449) (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 + (649199978090475913911895520699449345939697755076336190565905996162672625662711447117737422093882097744575055728449 : Int) * 1) * (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) = (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324 : Int) * 1 * 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH1)) = N3.frac (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324) (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324 : Int) * 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 = (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324 : Int) * 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P06LogY ^ 2) * q11EdgeS002G025082P06LogH1)) = q11EdgeS002G025082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 0 5 q11EdgeS002G025082P06LogH1 q11EdgeS002G025082P06LogH0 q11EdgeS002G025082P06LogH1_exact hBridge32
theorem q11EdgeS002G025082P06LogP0_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P06LogP0 := by
  have hBridge1 : q11EdgeS002G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P06LogP1_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P06LogP1 := by
  have hBridge1 : q11EdgeS002G025082P06LogP1 = N3.frac (22751204325213996009) (297009731078384289973225) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (22751204325213996009 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 1 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP0 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22751204325213996009 : Int) * 297009731078384289973225 = (22751204325213996009 : Int) * 297009731078384289973225 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP0 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 0 q11EdgeS002G025082P06LogP0 q11EdgeS002G025082P06LogP1 q11EdgeS002G025082P06LogP0_exact hBridge19
theorem q11EdgeS002G025082P06LogP2_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P06LogP2 := by
  have hBridge1 : q11EdgeS002G025082P06LogP2 = N3.frac (517617298247636039476032872141867928081) (88214780355254154765291205819556621271216900625) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP1 = N3.frac (22751204325213996009) (297009731078384289973225) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88214780355254154765291205819556621271216900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22751204325213996009 : Int) * (22751204325213996009 : Int) * (88214780355254154765291205819556621271216900625 : Int) = (517617298247636039476032872141867928081 : Int) * 297009731078384289973225 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP1 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (517617298247636039476032872141867928081) (88214780355254154765291205819556621271216900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88214780355254154765291205819556621271216900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88214780355254154765291205819556621271216900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (517617298247636039476032872141867928081 : Int) * 88214780355254154765291205819556621271216900625 = (517617298247636039476032872141867928081 : Int) * 88214780355254154765291205819556621271216900625 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP1 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 1 q11EdgeS002G025082P06LogP1 q11EdgeS002G025082P06LogP2 q11EdgeS002G025082P06LogP1_exact hBridge19
theorem q11EdgeS002G025082P06LogP3_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P06LogP3 := by
  have hBridge1 : q11EdgeS002G025082P06LogP3 = N3.frac (11776416914697200018367346620648675104726403168739433028729) (26200648190452773866762103123947684440602151534609587531954348735765625) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP2 = N3.frac (517617298247636039476032872141867928081) (88214780355254154765291205819556621271216900625) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (88214780355254154765291205819556621271216900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26200648190452773866762103123947684440602151534609587531954348735765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517617298247636039476032872141867928081 : Int) * (22751204325213996009 : Int) * (26200648190452773866762103123947684440602151534609587531954348735765625 : Int) = (11776416914697200018367346620648675104726403168739433028729 : Int) * 88214780355254154765291205819556621271216900625 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP2 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (11776416914697200018367346620648675104726403168739433028729) (26200648190452773866762103123947684440602151534609587531954348735765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26200648190452773866762103123947684440602151534609587531954348735765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26200648190452773866762103123947684440602151534609587531954348735765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11776416914697200018367346620648675104726403168739433028729 : Int) * 26200648190452773866762103123947684440602151534609587531954348735765625 = (11776416914697200018367346620648675104726403168739433028729 : Int) * 26200648190452773866762103123947684440602151534609587531954348735765625 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP2 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 2 q11EdgeS002G025082P06LogP2 q11EdgeS002G025082P06LogP3 q11EdgeS002G025082P06LogP2_exact hBridge19
theorem q11EdgeS002G025082P06LogP4_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P06LogP4 := by
  have hBridge1 : q11EdgeS002G025082P06LogP4 = N3.frac (267927667445182199343334550121881610220909625177867400836302266281995788342561) (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP3 = N3.frac (11776416914697200018367346620648675104726403168739433028729) (26200648190452773866762103123947684440602151534609587531954348735765625) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (26200648190452773866762103123947684440602151534609587531954348735765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11776416914697200018367346620648675104726403168739433028729 : Int) * (22751204325213996009 : Int) * (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 : Int) = (267927667445182199343334550121881610220909625177867400836302266281995788342561 : Int) * 26200648190452773866762103123947684440602151534609587531954348735765625 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP3 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (267927667445182199343334550121881610220909625177867400836302266281995788342561) (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267927667445182199343334550121881610220909625177867400836302266281995788342561 : Int) * 7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 = (267927667445182199343334550121881610220909625177867400836302266281995788342561 : Int) * 7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP3 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 3 q11EdgeS002G025082P06LogP3 q11EdgeS002G025082P06LogP4 q11EdgeS002G025082P06LogP3_exact hBridge19
theorem q11EdgeS002G025082P06LogP5_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P06LogP5 := by
  have hBridge1 : q11EdgeS002G025082P06LogP5 = N3.frac (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049) (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP4 = N3.frac (267927667445182199343334550121881610220909625177867400836302266281995788342561) (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267927667445182199343334550121881610220909625177867400836302266281995788342561 : Int) * (22751204325213996009 : Int) * (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 : Int) = (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049 : Int) * 7781847473125734339617745192615290445770996436192578352502375360835860592194183434631125390625 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP4 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049) (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049 : Int) * 2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 = (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049 : Int) * 2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP4 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 4 q11EdgeS002G025082P06LogP4 q11EdgeS002G025082P06LogP5 q11EdgeS002G025082P06LogP4_exact hBridge19
theorem q11EdgeS002G025082P06LogP6_exact : (q11EdgeS002G025082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P06LogP6 := by
  have hBridge1 : q11EdgeS002G025082P06LogP6 = N3.frac (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441) (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625) := rfl
  have hBridge2 : q11EdgeS002G025082P06LogP5 = N3.frac (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049) (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625) := rfl
  have hBridge3 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hInt4 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge8 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge10 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge9.trans hBridge8
  have hInt11 : (2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6095677106423326405647033393592198182073816397938593972321138276552416196673060772036441778839049 : Int) * (22751204325213996009 : Int) * (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 : Int) = (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441 : Int) * 2311284425286078674248224943331824893166111396318785017231120810634099020225456760456187079794124086057864898916015625 * 297009731078384289973225 := rfl
  have hBridge15 : (q11EdgeS002G025082P06LogP5 * (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441) (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441 : Int) * 686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 = (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441 : Int) * 686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 := rfl
  have hBridge19 : (q11EdgeS002G025082P06LogP5 * (q11EdgeS002G025082P06LogY ^ 2)) = q11EdgeS002G025082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06LogY ^ 2) 5 q11EdgeS002G025082P06LogP5 q11EdgeS002G025082P06LogP6 q11EdgeS002G025082P06LogP5_exact hBridge19
def q11EdgeS002G025082P06LogPositive : QI := ⟨((742876618715 : Rat) / 1099511627776), ((742876618717 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P06LogPositive_exact : logPos q11EdgeS002G025082P06LogArgument q11EdgeS002G025082P06LogK = q11EdgeS002G025082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P06LogArgument q11EdgeS002G025082P06LogK q11EdgeS002G025082P06LogDown q11EdgeS002G025082P06LogUp q11EdgeS002G025082P06LogY q11EdgeS002G025082P06LogH0 q11EdgeS002G025082P06LogP6 q11EdgeS002G025082P06LogPositive
    q11EdgeS002G025082P06LogDown_exact q11EdgeS002G025082P06LogUp_exact q11EdgeS002G025082P06LogY_exact q11EdgeS002G025082P06LogH0_exact q11EdgeS002G025082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06LogDown = N3.frac (270108084691) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G025082P06LogUp = N3.frac (1080432338765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P06LogY = N3.frac (-4769822253) (544985991635) := rfl
  have hBridge7 : q11EdgeS002G025082P06LogH0 = N3.frac (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324) (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875) := rfl
  have hBridge8 : q11EdgeS002G025082P06LogP6 = N3.frac (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441) (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270108084691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270108084690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (544985991635 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544985991634 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4769822253 : Int) * 1 < (0 : Int) * 544985991635 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4769822252 rfl
  have hBridge16 : q11EdgeS002G025082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G025082P06LogY) = N3.frac (4769822253) (544985991635) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4769822253) (544985991635))
  have hInt18 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4769822253 : Int) * (25424777878124955892644386272170773274173165057261711525732894822971251895105687076465175615157458828734258463131900324 : Int) * (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) = (-121271671300662536531378672656527868979368832865568930880307343860716772868543528004178107228731011220227981840900118239593109972 : Int) * 544985991635 * 25424128678146865416730474376650073824827225359506635189542328916975089222480024365018057877735364946636513888076171875 := rfl
  have hBridge22 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0) = N3.frac (-121271671300662536531378672656527868979368832865568930880307343860716772868543528004178107228731011220227981840900118239593109972) (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-121271671300662536531378672656527868979368832865568930880307343860716772868543528004178107228731011220227981840900118239593109972 : Int) * (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) = (-242543342601325073062757345313055737958737665731137861760614687721433545737087056008356214457462022440455963681800236479186219944 : Int) * 1 * 13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) = N3.frac (-242543342601325073062757345313055737958737665731137861760614687721433545737087056008356214457462022440455963681800236479186219944) (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (374118694874059415948654782680042180968395130644962545296556290201460083846793942037396568807236950215675984763445677113581262078536262361648153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4769822253 : Int) * (138683995348766319573970750683027026775173405686537312320049226383570557520467546193138327339363922430919342139355441 : Int) * (374118694874059415948654782680042180968395130644962545296556290201460083846793942037396568807236950215675984763445677113581262078536262361648153076171875 : Int) = (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 544985991635 * 686473965599876213685524600924529194698729589934118610561479501396799391233941513560563628682850025776288657657444958986301196726054931640625 := rfl
  have hBridge32 : ((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) = N3.frac (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573) (374118694874059415948654782680042180968395130644962545296556290201460083846793942037396568807236950215675984763445677113581262078536262361648153076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (544985991635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4769822253 : Int) * (-4769822253 : Int) * (297009731078384289973225 : Int) = (22751204325213996009 : Int) * 544985991635 * 544985991635 := rfl
  have hBridge37 : (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) = N3.frac (22751204325213996009) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G025082P06LogY ^ 2) = (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogY) := pow_two q11EdgeS002G025082P06LogY
  have hBridge39 : (q11EdgeS002G025082P06LogY ^ 2) = N3.frac (22751204325213996009) (297009731078384289973225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297009731078384289973225 - (22751204325213996009 : Int) * 1) * (297009731078384289973225 : Int) = (296986979874059075977216 : Int) * 1 * 297009731078384289973225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2)) = N3.frac (296986979874059075977216) (297009731078384289973225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (374118694874059415948654782680042180968395130644962545296556290201460083846793942037396568807236950215675984763445677113581262078536262361648153076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297009731078384289973225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (374090037055886058547471408851742017560913920899654035302917973753238133967182274975863228860570509269631728467902286840731374418481917827481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (296986979874059075977216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 297009731078384289973225 * (374090037055886058547471408851742017560913920899654035302917973753238133967182274975863228860570509269631728467902286840731374418481917827481600000000000 : Int) = (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 374118694874059415948654782680042180968395130644962545296556290201460083846793942037396568807236950215675984763445677113581262078536262361648153076171875 * (296986979874059075977216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))) = N3.frac (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573) (374090037055886058547471408851742017560913920899654035302917973753238133967182274975863228860570509269631728467902286840731374418481917827481600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (374090037055886058547471408851742017560913920899654035302917973753238133967182274975863228860570509269631728467902286840731374418481917827481600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * (187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 : Int) = (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 1 * 374090037055886058547471408851742017560913920899654035302917973753238133967182274975863228860570509269631728467902286840731374418481917827481600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2)))) = N3.frac (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573) (187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G025082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G025082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G025082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080432338765 : Int) * 274877906944 - (270108084691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080432338764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270108084691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1080432338764 : Int) = (1 : Int) * 1099511627776 * (270108084691 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) / q11EdgeS002G025082P06LogDown) = N3.frac (1) (1080432338764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-242543342601325073062757345313055737958737665731137861760614687721433545737087056008356214457462022440455963681800236479186219944 : Int) * 187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 - (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625) * (411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000 : Int) = (-7203221480772674476440211816657797495573161011847582403688767987077394870091984437884329740311835450361123820499481173947867755667950768144424319422451 : Int) * 13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 * 187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) = N3.frac (-7203221480772674476440211816657797495573161011847582403688767987077394870091984437884329740311835450361123820499481173947867755667950768144424319422451) (411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G025082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7203221480772674476440211816657797495573161011847582403688767987077394870091984437884329740311835450361123820499481173947867755667950768144424319422451 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000) * (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Int) = (13575496993465112280243485738724703271189704790272991859791917051058119489763401150151444642510967553237021465268557319122884784440779155729854613775194200764729 : Int) * 411499040761474664402218549736916219317005312989619438833209771128561947363900502473449551746627560196594901314692515524804511860330109610229760000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogK : Rat) * L2.lo)) = N3.frac (13575496993465112280243485738724703271189704790272991859791917051058119489763401150151444642510967553237021465268557319122884784440779155729854613775194200764729) (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-242543342601325073062757345313055737958737665731137861760614687721433545737087056008356214457462022440455963681800236479186219944 : Int) * 187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 + (661498007149494087200835166179017261712648938377442414818981858059789558856742604796336629650496320076364933384418209558428573 : Int) * 13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625) * (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) = (-36016107403863372382201044530332830188995886640864256080064082257110330046726796171820771386188882403468313583091553558820297098311219383521511311683649 : Int) * 13855793979115711203303745097682598972819422695096342953134912306625004584505877212548327477179431453551319379192641931711572265625 * 187045018527943029273735704425871008780456960449827017651458986876619066983591137487931614430285254634815864233951143420365687209240958913740800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) = N3.frac (-36016107403863372382201044530332830188995886640864256080064082257110330046726796171820771386188882403468313583091553558820297098311219383521511311683649) (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080432338764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36016107403863372382201044530332830188995886640864256080064082257110330046726796171820771386188882403468313583091553558820297098311219383521511311683649 : Int) * 1080432338764 + (1 : Int) * 2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000) * (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) = (-36016107401959046558187742558557777633832139825614892451614835135417065757677761969379081435862907768780830561751500445499227658933956401582311311683649 : Int) * 2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 * 1080432338764 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) / q11EdgeS002G025082P06LogDown)) = N3.frac (-36016107401959046558187742558557777633832139825614892451614835135417065757677761969379081435862907768780830561751500445499227658933956401582311311683649) (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G025082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36016107401959046558187742558557777633832139825614892451614835135417065757677761969379081435862907768780830561751500445499227658933956401582311311683649 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000) * (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Int) = (13575496993483709212138708509511212872420610629943964522520569701106146890026567254406184652301160639129521819755657350619203980006982866831063918899513112366791 : Int) * 2057495203807373322011092748684581096585026564948097194166048855642809736819502512367247758733137800982974506573462577624022559301650548051148800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) / q11EdgeS002G025082P06LogDown)) + ((q11EdgeS002G025082P06LogK : Rat) * L2.hi)) = N3.frac (13575496993483709212138708509511212872420610629943964522520569701106146890026567254406184652301160639129521819755657350619203980006982866831063918899513112366791) (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742876618715 : Int) * 20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 ≤ (13575496993465112280243485738724703271189704790272991859791917051058119489763401150151444642510967553237021465268557319122884784440779155729854613775194200764729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16776594545076534882619344867804511765749245825138768454279098033855026933510435868318014107370058380125704450488134385154173886708234577707568213342526797512704 rfl
  have hInt115 : (13575496993465112280243485738724703271189704790272991859791917051058119489763401150151444642510967553237021465268557319122884784440779155729854613775194200764729 : Int) * 1099511627776 < ((742876618715 : Int)+1) * 20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316132054604845215145232756068350505588904223182493207498722822031786902617518354018389786508240457598655965268336099455421418971946555604431786657473202487295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogK : Rat) * L2.lo))) = N3.frac (742876618715) 1099511627776 := root129_rdn_cert (742876618715 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742876618717 : Int)-1) * 20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 < (13575496993483709212138708509511212872420610629943964522520569701106146890026567254406184652301160639129521819755657350619203980006982866831063918899513112366791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17131410805150956170470878674777582510026324430795427842103968619171467161980189174070986324495406055169725258990451570016102946730738003713312752266368375586815 rfl
  have hInt119 : (13575496993483709212138708509511212872420610629943964522520569701106146890026567254406184652301160639129521819755657350619203980006982866831063918899513112366791 : Int) * 1099511627776 ≤ (742876618717 : Int) * 20092726599681380097764577623872862271338150048321261661777820855886813836127954222336403893878298837724360415756470484609595305680181133312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2961315794530423927293698949095279761311825617525833819673852236715346674147765048265417569382892782554635156766018914593492358949443129598687247733631624413184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) / q11EdgeS002G025082P06LogDown)) + ((q11EdgeS002G025082P06LogK : Rat) * L2.hi))) = N3.frac (742876618717) 1099511627776 := root129_rup_cert (742876618717 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G025082P06LogPositive.lo = N3.frac (742876618715) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G025082P06LogPositive.hi = N3.frac (742876618717) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742876618715 : Int) * 1099511627776 = (742876618715 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogK : Rat) * L2.lo))) = q11EdgeS002G025082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742876618717 : Int) * 1099511627776 = (742876618717 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G025082P06LogY * q11EdgeS002G025082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G025082P06LogY) * q11EdgeS002G025082P06LogP6) / ((1 : Rat) - (q11EdgeS002G025082P06LogY ^ 2))))) + ((q11EdgeS002G025082P06LogUp - q11EdgeS002G025082P06LogDown) / q11EdgeS002G025082P06LogDown)) + ((q11EdgeS002G025082P06LogK : Rat) * L2.hi))) = q11EdgeS002G025082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G025082P06LogValue : QI := ⟨((742876618715 : Rat) / 1099511627776), ((742876618717 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G025082P06LogValue_exact : logI q11EdgeS002G025082P06LogArgument = q11EdgeS002G025082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P06LogArgument q11EdgeS002G025082P06LogK q11EdgeS002G025082P06LogPositive q11EdgeS002G025082P06LogValue q11EdgeS002G025082P06LogK_exact q11EdgeS002G025082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06LogArgument = N3.frac (49780720405020297604416594869840450612084001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (49780720405020297604416594869840450612084001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49780720405020297604416594869840450612084000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P06LogPositive.lo = N3.frac (742876618715) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G025082P06LogPositive.hi = N3.frac (742876618717) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G025082P06LogValue.lo = N3.frac (742876618715) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G025082P06LogValue.hi = N3.frac (742876618717) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742876618715 : Int) * 1099511627776 = (742876618715 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G025082P06LogPositive.lo = q11EdgeS002G025082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742876618717 : Int) * 1099511627776 = (742876618717 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G025082P06LogPositive.hi = q11EdgeS002G025082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P06AtanMagnitude : Rat := ((2331393180805474680667 : Rat) / 309510892550000000000)
def q11EdgeS002G025082P06AtanReduced : Rat := ((309510892550000000000 : Rat) / 2331393180805474680667)
def q11EdgeS002G025082P06AtanRatio : Rat := ((-1093349610605474680667 : Rat) / 9635083615771898722668)
def q11EdgeS002G025082P06AtanDown : Rat := ((-31192012909 : Rat) / 274877906944)
def q11EdgeS002G025082P06AtanUp : Rat := ((-124768051635 : Rat) / 1099511627776)
def q11EdgeS002G025082P06AtanIndex : Nat := 1
theorem q11EdgeS002G025082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P06AtanArgument = q11EdgeS002G025082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P06AtanArgument = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (0 : Int) * 309510892550000000000 ≤ (2331393180805474680667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2331393180805474680667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P06AtanMagnitude = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2331393180805474680667 : Int) * 309510892550000000000 = (2331393180805474680667 : Int) * 309510892550000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P06AtanArgument = q11EdgeS002G025082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P06AtanMagnitude = q11EdgeS002G025082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P06AtanMagnitude = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (1 : Int) * 309510892550000000000 < (2331393180805474680667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2021882288255474680666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 309510892550000000000 * (2331393180805474680667 : Int) = (309510892550000000000 : Int) * 1 * (2331393180805474680667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P06AtanMagnitude) = N3.frac (309510892550000000000) (2331393180805474680667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P06AtanReduced = N3.frac (309510892550000000000) (2331393180805474680667) := rfl
  have hInt14 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309510892550000000000 : Int) * 2331393180805474680667 = (309510892550000000000 : Int) * 2331393180805474680667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P06AtanMagnitude) = q11EdgeS002G025082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P06AtanIndex_exact : atIdx q11EdgeS002G025082P06AtanReduced = q11EdgeS002G025082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P06AtanReduced = N3.frac (309510892550000000000) (2331393180805474680667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2331393180805474680667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331393180805474680666 rfl
  have hInt12 : (1 : Int) * 2331393180805474680667 ≤ (309510892550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144693959594525319333 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G025082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2331393180805474680667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2331393180805474680666 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (309510892550000000000 : Int) * 8 < (3 : Int) * 2331393180805474680667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4518092402016424042000 rfl
  have hBridge25 : q11EdgeS002G025082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G025082P06AtanIndex]
theorem q11EdgeS002G025082P06AtanRatio_exact : (q11EdgeS002G025082P06AtanReduced - (q11EdgeS002G025082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P06AtanReduced * ((q11EdgeS002G025082P06AtanIndex : Rat) / 4)) = q11EdgeS002G025082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P06AtanReduced = N3.frac (309510892550000000000) (2331393180805474680667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G025082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G025082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G025082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9325572723221898722668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((309510892550000000000 : Int) * 4 - (1 : Int) * 2331393180805474680667) * (9325572723221898722668 : Int) = (-1093349610605474680667 : Int) * 2331393180805474680667 * 4 := rfl
  have hBridge16 : (q11EdgeS002G025082P06AtanReduced - ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1093349610605474680667) (9325572723221898722668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309510892550000000000 : Int) * (1 : Int) * (2331393180805474680667 : Int) = (77377723137500000000 : Int) * 2331393180805474680667 * 4 := rfl
  have hBridge22 : (q11EdgeS002G025082P06AtanReduced * ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (77377723137500000000) (2331393180805474680667) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2331393180805474680667 + (77377723137500000000 : Int) * 1) * (2331393180805474680667 : Int) = (2408770903942974680667 : Int) * 1 * 2331393180805474680667 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P06AtanReduced * ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2408770903942974680667) (2331393180805474680667) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9325572723221898722668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2331393180805474680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9635083615771898722668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2408770903942974680667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1093349610605474680667 : Int) * 2331393180805474680667 * (9635083615771898722668 : Int) = (-1093349610605474680667 : Int) * 9325572723221898722668 * (2408770903942974680667 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P06AtanReduced - ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P06AtanReduced * ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1093349610605474680667) (9635083615771898722668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P06AtanRatio = N3.frac (-1093349610605474680667) (9635083615771898722668) := rfl
  have hInt35 : (9635083615771898722668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9635083615771898722668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1093349610605474680667 : Int) * 9635083615771898722668 = (-1093349610605474680667 : Int) * 9635083615771898722668 := rfl
  have hBridge38 : ((q11EdgeS002G025082P06AtanReduced - ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P06AtanReduced * ((q11EdgeS002G025082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P06AtanDown_exact : rdn q11EdgeS002G025082P06AtanRatio = q11EdgeS002G025082P06AtanDown := by
  have hBridge1 : q11EdgeS002G025082P06AtanRatio = N3.frac (-1093349610605474680667) (9635083615771898722668) := rfl
  have hInt2 : 0 < (9635083615771898722668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124768051636 : Int) * 9635083615771898722668 ≤ (-1093349610605474680667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4724624750276500278256 rfl
  have hInt4 : (-1093349610605474680667 : Int) * 1099511627776 < ((-124768051636 : Int)+1) * 9635083615771898722668 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4910458865495398444411 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P06AtanRatio) = N3.frac (-124768051636) 1099511627776 := root129_rdn_cert (-124768051636 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124768051636 : Int) * 274877906944 = (-31192012909 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P06AtanRatio) = q11EdgeS002G025082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P06AtanUp_exact : rup q11EdgeS002G025082P06AtanRatio = q11EdgeS002G025082P06AtanUp := by
  have hBridge1 : q11EdgeS002G025082P06AtanRatio = N3.frac (-1093349610605474680667) (9635083615771898722668) := rfl
  have hInt2 : 0 < (9635083615771898722668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124768051635 : Int)-1) * 9635083615771898722668 < (-1093349610605474680667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4724624750276500278255 rfl
  have hInt4 : (-1093349610605474680667 : Int) * 1099511627776 ≤ (-124768051635 : Int) * 9635083615771898722668 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4910458865495398444412 rfl
  have hBridge5 : (rup q11EdgeS002G025082P06AtanRatio) = N3.frac (-124768051635) 1099511627776 := root129_rup_cert (-124768051635 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P06AtanUp = N3.frac (-124768051635) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124768051635 : Int) * 1099511627776 = (-124768051635 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P06AtanRatio) = q11EdgeS002G025082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P06AtanH0 : Rat := ((8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G025082P06AtanH1 : Rat := ((37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G025082P06AtanH2 : Rat := ((296209650433632223334648529267818131136333432822825615734104955385035933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G025082P06AtanH3 : Rat := ((559589191744668670481439923616908994262594420015 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G025082P06AtanH4 : Rat := ((822380025961220553829967 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G025082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P06AtanP1 : Rat := ((972941669315222642281 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G025082P06AtanP2 : Rat := ((946615491889892048474297528184615288882961 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G025082P06AtanP3 : Rat := ((921001656879002170450072238510433940838406721537066091379074041 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G025082P06AtanP4 : Rat := ((896080889485942278598893768982913382324150125372077527518727372130155143395156127521 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G025082P06AtanP5 : Rat := ((871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G025082P06AtanP6 : Rat := ((848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G025082P06AtanH6_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 6 0 = q11EdgeS002G025082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P06AtanH5_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 5 1 = q11EdgeS002G025082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-972941669315222642281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH6)) = q11EdgeS002G025082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 5 0 q11EdgeS002G025082P06AtanH6 q11EdgeS002G025082P06AtanH5 q11EdgeS002G025082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_da93c6a2e74073f1 : q11EdgeS002G025082P06AtanH4 = N3.frac (822380025961220553829967) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanH4_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 4 2 = q11EdgeS002G025082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH4 = N3.frac (822380025961220553829967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_da93c6a2e74073f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-972941669315222642281 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-972941669315222642281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH5) = N3.frac (-972941669315222642281) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-972941669315222642281 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822380025961220553829967 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH5)) = N3.frac (822380025961220553829967) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822380025961220553829967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822380025961220553829967 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH5)) = q11EdgeS002G025082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 4 1 q11EdgeS002G025082P06AtanH5 q11EdgeS002G025082P06AtanH4 q11EdgeS002G025082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_05586b659f5d7713 : q11EdgeS002G025082P06AtanH3 = N3.frac (559589191744668670481439923616908994262594420015) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanH3_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 3 3 = q11EdgeS002G025082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH3 = N3.frac (559589191744668670481439923616908994262594420015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05586b659f5d7713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH4 = N3.frac (822380025961220553829967) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_da93c6a2e74073f1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-972941669315222642281 : Int) * (822380025961220553829967 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-800127795270206059663045755013011392139034727 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH4) = N3.frac (-800127795270206059663045755013011392139034727) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-800127795270206059663045755013011392139034727 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559589191744668670481439923616908994262594420015 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH4)) = N3.frac (559589191744668670481439923616908994262594420015) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559589191744668670481439923616908994262594420015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559589191744668670481439923616908994262594420015 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH4)) = q11EdgeS002G025082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 3 2 q11EdgeS002G025082P06AtanH4 q11EdgeS002G025082P06AtanH3 q11EdgeS002G025082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a507f112694cde3 : q11EdgeS002G025082P06AtanH2 = N3.frac (296209650433632223334648529267818131136333432822825615734104955385035933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanH2_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 2 4 = q11EdgeS002G025082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH2 = N3.frac (296209650433632223334648529267818131136333432822825615734104955385035933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a507f112694cde3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH3 = N3.frac (559589191744668670481439923616908994262594420015) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_05586b659f5d7713
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-972941669315222642281 : Int) * (559589191744668670481439923616908994262594420015 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-544447642346814141723866803411106754591044906860850387274375011654215 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH3) = N3.frac (-544447642346814141723866803411106754591044906860850387274375011654215) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-544447642346814141723866803411106754591044906860850387274375011654215 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296209650433632223334648529267818131136333432822825615734104955385035933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH3)) = N3.frac (296209650433632223334648529267818131136333432822825615734104955385035933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296209650433632223334648529267818131136333432822825615734104955385035933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296209650433632223334648529267818131136333432822825615734104955385035933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH3)) = q11EdgeS002G025082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 2 3 q11EdgeS002G025082P06AtanH3 q11EdgeS002G025082P06AtanH2 q11EdgeS002G025082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_91c023ecdbd9cf60 : q11EdgeS002G025082P06AtanH1 = N3.frac (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanH1_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 1 5 = q11EdgeS002G025082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH1 = N3.frac (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_91c023ecdbd9cf60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH2 = N3.frac (296209650433632223334648529267818131136333432822825615734104955385035933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7a507f112694cde3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-972941669315222642281 : Int) * (296209650433632223334648529267818131136333432822825615734104955385035933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-288194711760176697782214592461958934790497310267693717604943038633682729841038823528390083173 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH2) = N3.frac (-288194711760176697782214592461958934790497310267693717604943038633682729841038823528390083173) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-288194711760176697782214592461958934790497310267693717604943038633682729841038823528390083173 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH2)) = N3.frac (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH2)) = q11EdgeS002G025082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 1 4 q11EdgeS002G025082P06AtanH2 q11EdgeS002G025082P06AtanH1 q11EdgeS002G025082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6843bea58ce4dad9 : q11EdgeS002G025082P06AtanH0 = N3.frac (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanH0_exact : hsum (-q11EdgeS002G025082P06AtanDown ^ 2) 0 6 = q11EdgeS002G025082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge8 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (-972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P06AtanH0 = N3.frac (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6843bea58ce4dad9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P06AtanH1 = N3.frac (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_91c023ecdbd9cf60
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-972941669315222642281 : Int) * (37356230130901126176458661729343349481440638604678808194150932465435283689785423506740793425307 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-36345432902882559743623038353355618728215922943076560124766951199113140705702804026021204633315861135478665153605267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH1) = N3.frac (-36345432902882559743623038353355618728215922943076560124766951199113140705702804026021204633315861135478665153605267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-36345432902882559743623038353355618728215922943076560124766951199113140705702804026021204633315861135478665153605267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH1)) = N3.frac (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P06AtanDown ^ 2)) * q11EdgeS002G025082P06AtanH1)) = q11EdgeS002G025082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P06AtanDown ^ 2) 0 5 q11EdgeS002G025082P06AtanH1 q11EdgeS002G025082P06AtanH0 q11EdgeS002G025082P06AtanH1_exact hBridge33
theorem q11EdgeS002G025082P06AtanP0_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_10f3cd6c59854b30 : q11EdgeS002G025082P06AtanP1 = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP1_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP1 = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_10f3cd6c59854b30
  have hBridge2 : q11EdgeS002G025082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP0 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972941669315222642281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (972941669315222642281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP0 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 0 q11EdgeS002G025082P06AtanP0 q11EdgeS002G025082P06AtanP1 q11EdgeS002G025082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4fad940508cc3225 : q11EdgeS002G025082P06AtanP2 = N3.frac (946615491889892048474297528184615288882961) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP2_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP2 = N3.frac (946615491889892048474297528184615288882961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4fad940508cc3225
  have hBridge2 : q11EdgeS002G025082P06AtanP1 = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_10f3cd6c59854b30
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972941669315222642281 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (946615491889892048474297528184615288882961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP1 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (946615491889892048474297528184615288882961) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (946615491889892048474297528184615288882961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (946615491889892048474297528184615288882961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP1 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 1 q11EdgeS002G025082P06AtanP1 q11EdgeS002G025082P06AtanP2 q11EdgeS002G025082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a9a0ec462d8f179e : q11EdgeS002G025082P06AtanP3 = N3.frac (921001656879002170450072238510433940838406721537066091379074041) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP3_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP3 = N3.frac (921001656879002170450072238510433940838406721537066091379074041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a9a0ec462d8f179e
  have hBridge2 : q11EdgeS002G025082P06AtanP2 = N3.frac (946615491889892048474297528184615288882961) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4fad940508cc3225
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (946615491889892048474297528184615288882961 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (921001656879002170450072238510433940838406721537066091379074041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP2 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (921001656879002170450072238510433940838406721537066091379074041) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (921001656879002170450072238510433940838406721537066091379074041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (921001656879002170450072238510433940838406721537066091379074041 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP2 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 2 q11EdgeS002G025082P06AtanP2 q11EdgeS002G025082P06AtanP3 q11EdgeS002G025082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6522a9a79680f9b : q11EdgeS002G025082P06AtanP4 = N3.frac (896080889485942278598893768982913382324150125372077527518727372130155143395156127521) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP4_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP4 = N3.frac (896080889485942278598893768982913382324150125372077527518727372130155143395156127521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6522a9a79680f9b
  have hBridge2 : q11EdgeS002G025082P06AtanP3 = N3.frac (921001656879002170450072238510433940838406721537066091379074041) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a9a0ec462d8f179e
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (921001656879002170450072238510433940838406721537066091379074041 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (896080889485942278598893768982913382324150125372077527518727372130155143395156127521 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP3 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (896080889485942278598893768982913382324150125372077527518727372130155143395156127521) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (896080889485942278598893768982913382324150125372077527518727372130155143395156127521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (896080889485942278598893768982913382324150125372077527518727372130155143395156127521 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP3 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 3 q11EdgeS002G025082P06AtanP3 q11EdgeS002G025082P06AtanP4 q11EdgeS002G025082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce2a292003b09cf6 : q11EdgeS002G025082P06AtanP5 = N3.frac (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP5_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP5 = N3.frac (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce2a292003b09cf6
  have hBridge2 : q11EdgeS002G025082P06AtanP4 = N3.frac (896080889485942278598893768982913382324150125372077527518727372130155143395156127521) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c6522a9a79680f9b
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (896080889485942278598893768982913382324150125372077527518727372130155143395156127521 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP4 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP4 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 4 q11EdgeS002G025082P06AtanP4 q11EdgeS002G025082P06AtanP5 q11EdgeS002G025082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2af71cd2a40ecab8 : q11EdgeS002G025082P06AtanP6 = N3.frac (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanP6_exact : (q11EdgeS002G025082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P06AtanP6 = N3.frac (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2af71cd2a40ecab8
  have hBridge2 : q11EdgeS002G025082P06AtanP5 = N3.frac (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce2a292003b09cf6
  have hBridge3 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-31192012909 : Int) * (-31192012909 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (972941669315222642281 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P06AtanDown ^ 2) = (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanDown) := pow_two q11EdgeS002G025082P06AtanDown
  have hBridge10 : (q11EdgeS002G025082P06AtanDown ^ 2) = N3.frac (972941669315222642281) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871834436457922218258938162012929311103314480303641718978967734679131962397164592965342132362697402315401 : Int) * (972941669315222642281 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P06AtanP5 * (q11EdgeS002G025082P06AtanDown ^ 2)) = N3.frac (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P06AtanP5 * (q11EdgeS002G025082P06AtanDown ^ 2)) = q11EdgeS002G025082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P06AtanDown ^ 2) 5 q11EdgeS002G025082P06AtanP5 q11EdgeS002G025082P06AtanP6 q11EdgeS002G025082P06AtanP5_exact hBridge19
def q11EdgeS002G025082P06AtanSeries : QI := ⟨((-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661 : Rat) / (45045 * 2 ^ 494)), ((-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G025082P06AtanShifted : QI := ⟨((28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G025082P06AtanPositive : QI := ⟨((316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Rat) / (4295825958251953125 * 2 ^ 494)), ((316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G025082P06AtanValue : QI := ⟨((1581988552319 : Rat) / 1099511627776), ((1581988552321 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_194afa2e1c87351f : q11EdgeS002G025082P06AtanSeries.lo = N3.frac (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e294925b3ff995dd : q11EdgeS002G025082P06AtanSeries.hi = N3.frac (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanSeries_exact : atser q11EdgeS002G025082P06AtanRatio = q11EdgeS002G025082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P06AtanRatio q11EdgeS002G025082P06AtanDown q11EdgeS002G025082P06AtanUp q11EdgeS002G025082P06AtanH0 q11EdgeS002G025082P06AtanP6 q11EdgeS002G025082P06AtanSeries
    q11EdgeS002G025082P06AtanDown_exact q11EdgeS002G025082P06AtanUp_exact q11EdgeS002G025082P06AtanH0_exact q11EdgeS002G025082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06AtanDown = N3.frac (-31192012909) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G025082P06AtanUp = N3.frac (-124768051635) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P06AtanH0 = N3.frac (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6843bea58ce4dad9
  have hBridge7 : q11EdgeS002G025082P06AtanP6 = N3.frac (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2af71cd2a40ecab8
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-31192012909 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31192012908 rfl
  have hBridge11 : q11EdgeS002G025082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-31192012909 : Int) * (8496651534003796844665556583333995745934365112817096733902785339157850980434161869008380831190198682326706708997214573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-265027664331921083633821508735023929565735800865710122679797418250067630970400683442704981915672827133409425822498023406058922857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) = N3.frac (-265027664331921083633821508735023929565735800865710122679797418250067630970400683442704981915672827133409425822498023406058922857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G025082P06AtanDown) = N3.frac (31192012909) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-31192012909) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (31192012909 : Int) * (848244051973867245996866409631411114398980261029352662699628117519158905757343492845720591153974735971255029942584590560069681 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) = N3.frac (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat)) = N3.frac (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-265027664331921083633821508735023929565735800865710122679797418250067630970400683442704981915672827133409425822498023406058922857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) - (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat))) = N3.frac (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-265027664331921083633821508735023929565735800865710122679797418250067630970400683442704981915672827133409425822498023406058922857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (26458439419151334067786535622771457412219068078463757882840323031156973643205372650390865824681891171075253546900280077574173029691512029 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260324013887360867770803286860008201928306417028911659063968600888566751835094612281823513780749543169010517874037749175074136655986607261665934431509691 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) + (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat))) = N3.frac (-260324013887360867770803286860008201928306417028911659063968600888566751835094612281823513780749543169010517874037749175074136655986607261665934431509691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-124768051635 : Int) * 274877906944 - (-31192012909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G025082P06AtanUp - q11EdgeS002G025082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-260324013887360867770803286860008201928306417028911659063968600888566751835094612281823513780749543169010517874037749175074136655986607261665934431509691 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) + (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P06AtanUp - q11EdgeS002G025082P06AtanDown)) = N3.frac (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G025082P06AtanSeries.lo = N3.frac (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_194afa2e1c87351f
  have hBridge53 : q11EdgeS002G025082P06AtanSeries.hi = N3.frac (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e294925b3ff995dd
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) - (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat))) = q11EdgeS002G025082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G025082P06AtanDown * q11EdgeS002G025082P06AtanH0) + (((-q11EdgeS002G025082P06AtanDown) * q11EdgeS002G025082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P06AtanUp - q11EdgeS002G025082P06AtanDown)) = q11EdgeS002G025082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9416f8551f59deed : q11EdgeS002G025082P06AtanShifted.lo = N3.frac (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b42fe82b005425f3 : q11EdgeS002G025082P06AtanShifted.hi = N3.frac (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanShifted_exact : atanS q11EdgeS002G025082P06AtanReduced = q11EdgeS002G025082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P06AtanReduced q11EdgeS002G025082P06AtanRatio q11EdgeS002G025082P06AtanIndex q11EdgeS002G025082P06AtanSeries q11EdgeS002G025082P06AtanShifted
    q11EdgeS002G025082P06AtanIndex_exact q11EdgeS002G025082P06AtanRatio_exact q11EdgeS002G025082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G025082P06AtanSeries.lo = N3.frac (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_194afa2e1c87351f
  have hBridge9 : q11EdgeS002G025082P06AtanSeries.hi = N3.frac (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e294925b3ff995dd
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-260324013887544224755978005605097962620172223228778337205752354730694835273700530109170927013216751869175563379853300682154155596924196280761696609870661 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G025082P06AtanSeries.lo) = N3.frac (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-260324013885265478949305967667381367309022246516914233458070345398942449369680730890907161175550933512728823166153938116785864016945579029322833812020411 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G025082P06AtanSeries.hi) = N3.frac (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G025082P06AtanShifted.lo = N3.frac (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9416f8551f59deed
  have hBridge21 : q11EdgeS002G025082P06AtanShifted.hi = N3.frac (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b42fe82b005425f3
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G025082P06AtanSeries.lo) = q11EdgeS002G025082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G025082P06AtanSeries.hi) = q11EdgeS002G025082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G025082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9cd2aec9dcb772d1 : q11EdgeS002G025082P06AtanPositive.lo = N3.frac (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e820d8aa273b2747 : q11EdgeS002G025082P06AtanPositive.hi = N3.frac (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G025082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P06AtanPositive_exact : atanP q11EdgeS002G025082P06AtanMagnitude = q11EdgeS002G025082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P06AtanMagnitude q11EdgeS002G025082P06AtanReduced q11EdgeS002G025082P06AtanShifted q11EdgeS002G025082P06AtanPositive
    q11EdgeS002G025082P06AtanReduced_exact q11EdgeS002G025082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06AtanMagnitude = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (1 : Int) * 309510892550000000000 < (2331393180805474680667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2021882288255474680666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P06AtanShifted.lo = N3.frac (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9416f8551f59deed
  have hBridge24 : q11EdgeS002G025082P06AtanShifted.hi = N3.frac (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b42fe82b005425f3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28999652825993313043291228002711649206750939469063211248017786039018357032064749066448096721188568654336603465885104926122177569131776876233651857233249269053648530997 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P06AtanShifted.hi) = N3.frac (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (28999652825775994907907636666879730608064651515587346945688296630346244202466237505709023999992290461545223214992465900521484876000086566456827737986297308936763871691 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P06AtanShifted.lo) = N3.frac (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P06AtanPositive.lo = N3.frac (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cd2aec9dcb772d1
  have hBridge46 : q11EdgeS002G025082P06AtanPositive.hi = N3.frac (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e820d8aa273b2747
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P06AtanShifted.hi) = q11EdgeS002G025082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P06AtanShifted.lo) = q11EdgeS002G025082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P06AtanValue_exact : atanI q11EdgeS002G025082P06AtanArgument = q11EdgeS002G025082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P06AtanArgument q11EdgeS002G025082P06AtanMagnitude q11EdgeS002G025082P06AtanPositive q11EdgeS002G025082P06AtanValue
    q11EdgeS002G025082P06AtanMagnitude_exact q11EdgeS002G025082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06AtanArgument = N3.frac (2331393180805474680667) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (0 : Int) * 309510892550000000000 ≤ (2331393180805474680667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2331393180805474680667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P06AtanPositive.lo = N3.frac (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9cd2aec9dcb772d1
  have hBridge10 : q11EdgeS002G025082P06AtanPositive.hi = N3.frac (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e820d8aa273b2747
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1581988552319 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189321198779752566956582791962877314975047305721935397735420566047985010181746567705763001858818702913032920474010152454281953387588378533942962888117645503177601056768 rfl
  have hInt13 : (316131699396873951256890766254640083895592035878156592053790188637361460009462010388288105454724993993463198747990145508905737900570289536440294940295836369223359402443 : Int) * 1099511627776 < ((1581988552319 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30396244109284730016204781812174522903773949491101517093408692149397599154403967229110730035704728088364585951558224621226568588151528984216163639882354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P06AtanPositive.lo) = N3.frac (1581988552319) 1099511627776 := root129_rdn_cert (1581988552319 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1581988552321 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 208547573879482338213646884467138752081898044316302038099786495178710810005461895527572770853358176274236555903636904701168027366304732951185783841181535917718963748863 rfl
  have hInt17 : (316131699397091269393372944804917188979142261700507715545513784322098757413204668240014091222602024860928947658355401689513418125829821731594661669421487866931039694389 : Int) * 1099511627776 ≤ (1581988552321 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11169869009554958759140689307913085796923210896734876729042763018671799330688639407300961041165254727160950521931472374340494609435174566973342686818464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS002G025082P06AtanPositive.hi) = N3.frac (1581988552321) 1099511627776 := root129_rup_cert (1581988552321 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P06AtanValue.lo = N3.frac (1581988552319) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P06AtanValue.hi = N3.frac (1581988552321) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581988552319 : Int) * 1099511627776 = (1581988552319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P06AtanPositive.lo) = q11EdgeS002G025082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581988552321 : Int) * 1099511627776 = (1581988552321 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P06AtanPositive.hi) = q11EdgeS002G025082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P06 : EV := ⟨⟨((-179983740167 : Rat) / 274877906944), ((-719934960665 : Rat) / 1099511627776)⟩, ⟨((742876618715 : Rat) / 2199023255552), ((742876618717 : Rat) / 2199023255552)⟩, ⟨((1581988552319 : Rat) / 1099511627776), ((1581988552321 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P06AtU_exact : edge q11EdgeS002G025082P06U q11EdgeS002G025082Y = q11EdgeS002G025082P06 := by
  refine q11Edge082_exact q11EdgeS002G025082P06U q11EdgeS002G025082Y q11EdgeS002G025082P06LogArgument q11EdgeS002G025082P06AtanArgument q11EdgeS002G025082P06LogValue q11EdgeS002G025082P06AtanValue q11EdgeS002G025082P06
    q11EdgeS002G025082P06LogArgument_exact q11EdgeS002G025082P06AtanArgument_exact q11EdgeS002G025082P06LogValue_exact q11EdgeS002G025082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P06U = N3.frac (6994179542416424042001) (5032881635875131245000) := rfl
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
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (6994179542416424042001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6994179542416424042001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P06LogValue.lo = N3.frac (742876618715) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G025082P06LogValue.hi = N3.frac (742876618717) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (742876618715 : Int) * (2199023255552 : Int) = (742876618715 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) = N3.frac (742876618715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (742876618717 : Int) * (2199023255552 : Int) = (742876618717 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) = N3.frac (742876618717) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P06AtanValue.lo = N3.frac (1581988552319) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P06AtanValue.hi = N3.frac (1581988552321) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((742876618715 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456146636837 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1456146636837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6994179542416424042001 : Int) * (-1456146636837 : Int) * (11067423759730006546935174922240000 : Int) = (-10184551018123823456911825781790837 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10184551018123823456911825781790837) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1581988552319 : Int) * (37757313590781954649751552 : Int) = (10022707877295361537734375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.lo) = N3.frac (10022707877295361537734375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11067423759730006546935174922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10184551018123823456911825781790837 : Int) * 37757313590781954649751552 + (10022707877295361537734375 : Int) * 11067423759730006546935174922240000) * (11067423759730006546935174922240000 : Int) = (-7246694885131007082971125781790837 : Int) * 11067423759730006546935174922240000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.lo)) = N3.frac (-7246694885131007082971125781790837) (11067423759730006546935174922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((742876618717 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1456146636835 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1456146636835) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2213484751946001309387034984448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6994179542416424042001 : Int) * (-1456146636835 : Int) * (2213484751946001309387034984448000 : Int) = (-2036910203621967019565398586741367 : Int) * 5032881635875131245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2036910203621967019565398586741367) (2213484751946001309387034984448000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1581988552321 : Int) * (37757313590781954649751552 : Int) = (10022707877308032562265625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.hi) = N3.frac (10022707877308032562265625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2213484751946001309387034984448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2213484751946001309387034984448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2036910203621967019565398586741367 : Int) * 37757313590781954649751552 + (10022707877308032562265625 : Int) * 2213484751946001309387034984448000) * (2213484751946001309387034984448000 : Int) = (-1449338977022660918635138586741367 : Int) * 2213484751946001309387034984448000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.hi)) = N3.frac (-1449338977022660918635138586741367) (2213484751946001309387034984448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11067423759730006546935174922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-719934960668 : Int) * 11067423759730006546935174922240000 ≤ (-7246694885131007082971125781790837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10904008859389654844470588224831488 rfl
  have hInt80 : (-7246694885131007082971125781790837 : Int) * 1099511627776 < ((-719934960668 : Int)+1) * 11067423759730006546935174922240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163414900340351702464586697408511 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.lo))) = N3.frac (-719934960668) 1099511627776 := root129_rdn_cert (-719934960668 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2213484751946001309387034984448000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-719934960665 : Int)-1) * 2213484751946001309387034984448000 < (-1449338977022660918635138586741367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1646650942118808359588200036958207 rfl
  have hInt84 : (-1449338977022660918635138586741367 : Int) * 1099511627776 ≤ (-719934960665 : Int) * 2213484751946001309387034984448000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566833809827192949798834947489792 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.hi))) = N3.frac (-719934960665) 1099511627776 := root129_rup_cert (-719934960665 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P06.g.lo = N3.frac (-179983740167) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-719934960668 : Int) * 274877906944 = (-179983740167 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.lo))) = q11EdgeS002G025082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P06.g.hi = N3.frac (-719934960665) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-719934960665 : Int) * 1099511627776 = (-719934960665 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P06AtanValue.hi))) = q11EdgeS002G025082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P06.l.lo = N3.frac (742876618715) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742876618715 : Int) * 2199023255552 = (742876618715 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.lo) = q11EdgeS002G025082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P06.l.hi = N3.frac (742876618717) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (742876618717 : Int) * 2199023255552 = (742876618717 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P06LogValue.hi) = q11EdgeS002G025082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P06.a.lo = N3.frac (1581988552319) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1581988552319 : Int) * 1099511627776 = (1581988552319 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P06AtanValue.lo = q11EdgeS002G025082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P06.a.hi = N3.frac (1581988552321) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1581988552321 : Int) * 1099511627776 = (1581988552321 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P06AtanValue.hi = q11EdgeS002G025082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P06_exact : edge (q11EdgeS002G025082X - pinnedEdge 6) q11EdgeS002G025082Y = q11EdgeS002G025082P06 := by
  rw [q11EdgeS002G025082P06U_exact]
  exact q11EdgeS002G025082P06AtU_exact

end Li2Lean.P0.Q11Data
end
