/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082E0U : Rat := ((12025867303023837344449 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082E0LogArgument : Rat := ((145692072812464274089502223521084380271113601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082E0AtanArgument : Rat := ((12025867303023837344449 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082E0U_exact : q11EdgeS002G037082X = q11EdgeS002G037082E0U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082E0U = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025867303023837344449 : Int) * 5040830206232774005000 = (12025867303023837344449 : Int) * 5040830206232774005000 := rfl
  have hBridge6 : q11EdgeS002G037082X = q11EdgeS002G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G037082E0LogArgument_exact : q11EdgeS002G037082E0U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082E0LogArgument := by
  have hBridge1 : q11EdgeS002G037082E0U = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12025867303023837344449 : Int) * (12025867303023837344449 : Int) * (25409969168068750907205373797403740025000000 : Int) = (144621484389937823291399723521084380271113601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082E0U * q11EdgeS002G037082E0U) = N3.frac (144621484389937823291399723521084380271113601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0U ^ 2) = (q11EdgeS002G037082E0U * q11EdgeS002G037082E0U) := pow_two q11EdgeS002G037082E0U
  have hBridge8 : (q11EdgeS002G037082E0U ^ 2) = N3.frac (144621484389937823291399723521084380271113601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144621484389937823291399723521084380271113601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082E0U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082E0LogArgument = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 = (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082E0U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082E0AtanArgument_exact : q11EdgeS002G037082E0U / q11EdgeS002G037082Y = q11EdgeS002G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G037082E0U = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12025867303023837344449 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (12025867303023837344449 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082E0U / q11EdgeS002G037082Y) = N3.frac (12025867303023837344449) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082E0AtanArgument = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12025867303023837344449 : Int) * 1034692428950000000000 = (12025867303023837344449 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082E0U / q11EdgeS002G037082Y) = q11EdgeS002G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082E0LogK : Int := 3
def q11EdgeS002G037082E0LogDown : Rat := ((394013977035 : Rat) / 549755813888)
def q11EdgeS002G037082E0LogUp : Rat := ((788027954071 : Rat) / 1099511627776)
def q11EdgeS002G037082E0LogY : Rat := ((-155741836853 : Rat) / 943769790923)
theorem q11EdgeS002G037082E0LogK_exact : logRed q11EdgeS002G037082E0LogArgument = q11EdgeS002G037082E0LogK := by
  have hBridge1 : q11EdgeS002G037082E0LogArgument = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8786951250015081341159992405915722072153599 : Int) * 145692072812464274089502223521084380271113601 + (50381373265321052810151210447684425134659362 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082E0LogArgument.num = (145692072812464274089502223521084380271113601 : Int) ∧ q11EdgeS002G037082E0LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-8786951250015081341159992405915722072153599) (50381373265321052810151210447684425134659362) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145692072812464274089502223521084380271113601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145692072812464274089502223521084380271113601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145692072812464274089502223521084380271113601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101639876672275003628821495189614960100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145692072812464274089502223521084380271113601 : Int) * 1 * (101639876672275003628821495189614960100000000 : Int) = (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082E0LogArgument / pow2z (2 : Int)) = N3.frac (145692072812464274089502223521084380271113601) (101639876672275003628821495189614960100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101639876672275003628821495189614960100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101639876672275003628821495189614960099999999 rfl
  have hInt41 : (4 : Int) * 101639876672275003628821495189614960100000000 < (145692072812464274089502223521084380271113601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30516711748292807753220689804793300413340802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145692072812464274089502223521084380271113601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G037082E0LogDown_exact : rdn (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK) = q11EdgeS002G037082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogArgument = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203279753344550007257642990379229920200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145692072812464274089502223521084380271113601 : Int) * 1 * (203279753344550007257642990379229920200000000 : Int) = (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK) = N3.frac (145692072812464274089502223521084380271113601) (203279753344550007257642990379229920200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203279753344550007257642990379229920200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788027954070 : Int) * 203279753344550007257642990379229920200000000 ≤ (145692072812464274089502223521084380271113601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132126381950753018217633771204930413722981376 rfl
  have hInt18 : (145692072812464274089502223521084380271113601 : Int) * 1099511627776 < ((788027954070 : Int)+1) * 203279753344550007257642990379229920200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71153371393796989040009219174299506477018623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK)) = N3.frac (788027954070) 1099511627776 := root129_rdn_cert (788027954070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082E0LogDown = N3.frac (394013977035) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788027954070 : Int) * 549755813888 = (394013977035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK)) = q11EdgeS002G037082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082E0LogUp_exact : rup (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK) = q11EdgeS002G037082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogArgument = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203279753344550007257642990379229920200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145692072812464274089502223521084380271113601 : Int) * 1 * (203279753344550007257642990379229920200000000 : Int) = (145692072812464274089502223521084380271113601 : Int) * 25409969168068750907205373797403740025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK) = N3.frac (145692072812464274089502223521084380271113601) (203279753344550007257642990379229920200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203279753344550007257642990379229920200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788027954071 : Int)-1) * 203279753344550007257642990379229920200000000 < (145692072812464274089502223521084380271113601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132126381950753018217633771204930413722981375 rfl
  have hInt18 : (145692072812464274089502223521084380271113601 : Int) * 1099511627776 ≤ (788027954071 : Int) * 203279753344550007257642990379229920200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71153371393796989040009219174299506477018624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK)) = N3.frac (788027954071) 1099511627776 := root129_rup_cert (788027954071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082E0LogUp = N3.frac (788027954071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788027954071 : Int) * 1099511627776 = (788027954071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082E0LogArgument / pow2z q11EdgeS002G037082E0LogK)) = q11EdgeS002G037082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082E0LogY_exact : logCoordinate q11EdgeS002G037082E0LogDown = q11EdgeS002G037082E0LogY := by
  have hBridge1 : q11EdgeS002G037082E0LogDown = N3.frac (394013977035) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394013977035 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-155741836853 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082E0LogDown - (1 : Rat)) = N3.frac (-155741836853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394013977035 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (943769790923 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082E0LogDown + (1 : Rat)) = N3.frac (943769790923) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155741836853 : Int) * 549755813888 * (943769790923 : Int) = (-155741836853 : Int) * 549755813888 * (943769790923 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082E0LogDown - (1 : Rat)) / (q11EdgeS002G037082E0LogDown + (1 : Rat))) = N3.frac (-155741836853) (943769790923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082E0LogDown = ((q11EdgeS002G037082E0LogDown - (1 : Rat)) / (q11EdgeS002G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082E0LogDown = N3.frac (-155741836853) (943769790923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt23 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155741836853 : Int) * 943769790923 = (-155741836853 : Int) * 943769790923 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082E0LogDown = q11EdgeS002G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082E0LogH0 : Rat := ((1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772 : Rat) / 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785)
def q11EdgeS002G037082E0LogH1 : Rat := ((739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243 : Rat) / 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665)
def q11EdgeS002G037082E0LogH2 : Rat := ((499431082519970568773742569029694290233156714954124192238875951920430644832 : Rat) / 2448497531265786532571499157300532587804384131879420829565322932192844278385)
def q11EdgeS002G037082E0LogH3 : Rat := ((80242158226925632834664814500550278664821075636159 : Rat) / 549790868426402028620659879614302276594077863541413)
def q11EdgeS002G037082E0LogH4 : Rat := ((10016015278564392685603700 : Rat) / 88179440407625470186000971)
def q11EdgeS002G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082E0LogP1 : Rat := ((24255519746346468943609 : Rat) / 890701418258843133191929)
def q11EdgeS002G037082E0LogP2 : Rat := ((588330238165403473122287760735513536421944881 : Rat) / 793349016488314615614227820511258696383950741041)
def q11EdgeS002G037082E0LogP3 : Rat := ((14270255709193664912485029768758310731468117772633351214605295215529 : Rat) / 706637094160400153700288357085290790131135391595792447204999403230258089)
def q11EdgeS002G037082E0LogP4 : Rat := ((346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161 : Rat) / 629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681)
def q11EdgeS002G037082E0LogP5 : Rat := ((8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049 : Rat) / 560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649)
def q11EdgeS002G037082E0LogP6 : Rat := ((203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841 : Rat) / 499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921)
theorem q11EdgeS002G037082E0LogH6_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 6 0 = q11EdgeS002G037082E0LogH6 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082E0LogH5_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 5 1 = q11EdgeS002G037082E0LogH5 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 890701418258843133191929 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH6)) = q11EdgeS002G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 5 0 q11EdgeS002G037082E0LogH6 q11EdgeS002G037082E0LogH5 q11EdgeS002G037082E0LogH6_exact hBridge32
theorem q11EdgeS002G037082E0LogH4_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 4 2 = q11EdgeS002G037082E0LogH4 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH4 = N3.frac (10016015278564392685603700) (88179440407625470186000971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9797715600847274465111219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (1 : Int) * (9797715600847274465111219 : Int) = (24255519746346468943609 : Int) * 890701418258843133191929 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH5) = N3.frac (24255519746346468943609) (9797715600847274465111219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9797715600847274465111219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88179440407625470186000971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9797715600847274465111219 + (24255519746346468943609 : Int) * 9) * (88179440407625470186000971 : Int) = (10016015278564392685603700 : Int) * 9 * 9797715600847274465111219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH5)) = N3.frac (10016015278564392685603700) (88179440407625470186000971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88179440407625470186000971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88179440407625470186000971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10016015278564392685603700 : Int) * 88179440407625470186000971 = (10016015278564392685603700 : Int) * 88179440407625470186000971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH5)) = q11EdgeS002G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 4 1 q11EdgeS002G037082E0LogH5 q11EdgeS002G037082E0LogH4 q11EdgeS002G037082E0LogH5_exact hBridge32
theorem q11EdgeS002G037082E0LogH3_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 3 3 = q11EdgeS002G037082E0LogH3 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH3 = N3.frac (80242158226925632834664814500550278664821075636159) (549790868426402028620659879614302276594077863541413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH4 = N3.frac (10016015278564392685603700) (88179440407625470186000971) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88179440407625470186000971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78541552632343146945808554230614610942011123363059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (10016015278564392685603700 : Int) * (78541552632343146945808554230614610942011123363059 : Int) = (242943656368926555550894324276523960401421753300 : Int) * 890701418258843133191929 * 88179440407625470186000971 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH4) = N3.frac (242943656368926555550894324276523960401421753300) (78541552632343146945808554230614610942011123363059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78541552632343146945808554230614610942011123363059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549790868426402028620659879614302276594077863541413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78541552632343146945808554230614610942011123363059 + (242943656368926555550894324276523960401421753300 : Int) * 7) * (549790868426402028620659879614302276594077863541413 : Int) = (80242158226925632834664814500550278664821075636159 : Int) * 7 * 78541552632343146945808554230614610942011123363059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH4)) = N3.frac (80242158226925632834664814500550278664821075636159) (549790868426402028620659879614302276594077863541413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (549790868426402028620659879614302276594077863541413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549790868426402028620659879614302276594077863541413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80242158226925632834664814500550278664821075636159 : Int) * 549790868426402028620659879614302276594077863541413 = (80242158226925632834664814500550278664821075636159 : Int) * 549790868426402028620659879614302276594077863541413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH4)) = q11EdgeS002G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 3 2 q11EdgeS002G037082E0LogH4 q11EdgeS002G037082E0LogH3 q11EdgeS002G037082E0LogH4_exact hBridge32
theorem q11EdgeS002G037082E0LogH2_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 2 4 = q11EdgeS002G037082E0LogH2 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH2 = N3.frac (499431082519970568773742569029694290233156714954124192238875951920430644832) (2448497531265786532571499157300532587804384131879420829565322932192844278385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH3 = N3.frac (80242158226925632834664814500550278664821075636159) (549790868426402028620659879614302276594077863541413) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549790868426402028620659879614302276594077863541413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489699506253157306514299831460106517560876826375884165913064586438568855677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (80242158226925632834664814500550278664821075636159 : Int) * (489699506253157306514299831460106517560876826375884165913064586438568855677 : Int) = (1946315253362652451888547513917554534455977715648005265162273096372357831 : Int) * 890701418258843133191929 * 549790868426402028620659879614302276594077863541413 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH3) = N3.frac (1946315253362652451888547513917554534455977715648005265162273096372357831) (489699506253157306514299831460106517560876826375884165913064586438568855677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489699506253157306514299831460106517560876826375884165913064586438568855677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2448497531265786532571499157300532587804384131879420829565322932192844278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 489699506253157306514299831460106517560876826375884165913064586438568855677 + (1946315253362652451888547513917554534455977715648005265162273096372357831 : Int) * 5) * (2448497531265786532571499157300532587804384131879420829565322932192844278385 : Int) = (499431082519970568773742569029694290233156714954124192238875951920430644832 : Int) * 5 * 489699506253157306514299831460106517560876826375884165913064586438568855677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH3)) = N3.frac (499431082519970568773742569029694290233156714954124192238875951920430644832) (2448497531265786532571499157300532587804384131879420829565322932192844278385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2448497531265786532571499157300532587804384131879420829565322932192844278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2448497531265786532571499157300532587804384131879420829565322932192844278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (499431082519970568773742569029694290233156714954124192238875951920430644832 : Int) * 2448497531265786532571499157300532587804384131879420829565322932192844278385 = (499431082519970568773742569029694290233156714954124192238875951920430644832 : Int) * 2448497531265786532571499157300532587804384131879420829565322932192844278385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH3)) = q11EdgeS002G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 2 3 q11EdgeS002G037082E0LogH3 q11EdgeS002G037082E0LogH2 q11EdgeS002G037082E0LogH3_exact hBridge32
theorem q11EdgeS002G037082E0LogH1_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 1 5 = q11EdgeS002G037082E0LogH1 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH1 = N3.frac (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243) (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH2 = N3.frac (499431082519970568773742569029694290233156714954124192238875951920430644832) (2448497531265786532571499157300532587804384131879420829565322932192844278385) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2448497531265786532571499157300532587804384131879420829565322932192844278385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (499431082519970568773742569029694290233156714954124192238875951920430644832 : Int) * (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) = (12113960484002338929796557398029327387522819584371553682321855742433345914189554733011293715278688 : Int) * 890701418258843133191929 * 2448497531265786532571499157300532587804384131879420829565322932192844278385 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH2) = N3.frac (12113960484002338929796557398029327387522819584371553682321855742433345914189554733011293715278688) (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 + (12113960484002338929796557398029327387522819584371553682321855742433345914189554733011293715278688 : Int) * 3) * (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) = (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243 : Int) * 3 * 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH2)) = N3.frac (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243) (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243 : Int) * 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 = (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243 : Int) * 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH2)) = q11EdgeS002G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 1 4 q11EdgeS002G037082E0LogH2 q11EdgeS002G037082E0LogH1 q11EdgeS002G037082E0LogH2_exact hBridge32
theorem q11EdgeS002G037082E0LogH0_exact : hsum (q11EdgeS002G037082E0LogY ^ 2) 0 6 = q11EdgeS002G037082E0LogH0 := by
  have hBridge1 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt2 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge6 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge8 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E0LogH0 = N3.frac (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772) (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E0LogH1 = N3.frac (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243) (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665) := rfl
  have hInt19 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24255519746346468943609 : Int) * (739074035051239729613888827488600647355862616997410699278465711452338954092153384126723956952330243 : Int) * (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) = (17926624851197307583602425478303675447362851502222989707224520069183469832436434402922984234782880628150704528463112266987 : Int) * 890701418258843133191929 * 2180880223701712172052276810271713959905019392239117436788431567129716824533891488181137989711154665 := rfl
  have hBridge23 : ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH1) = N3.frac (17926624851197307583602425478303675447362851502222989707224520069183469832436434402922984234782880628150704528463112266987) (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 + (17926624851197307583602425478303675447362851502222989707224520069183469832436434402922984234782880628150704528463112266987 : Int) * 1) * (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) = (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772 : Int) * 1 * 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH1)) = N3.frac (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772) (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772 : Int) * 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 = (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772 : Int) * 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082E0LogY ^ 2) * q11EdgeS002G037082E0LogH1)) = q11EdgeS002G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 0 5 q11EdgeS002G037082E0LogH1 q11EdgeS002G037082E0LogH0 q11EdgeS002G037082E0LogH1_exact hBridge32
theorem q11EdgeS002G037082E0LogP0_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082E0LogP0 := by
  have hBridge1 : q11EdgeS002G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082E0LogP1_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082E0LogP1 := by
  have hBridge1 : q11EdgeS002G037082E0LogP1 = N3.frac (24255519746346468943609) (890701418258843133191929) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24255519746346468943609 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 1 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP0 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24255519746346468943609 : Int) * 890701418258843133191929 = (24255519746346468943609 : Int) * 890701418258843133191929 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP0 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 0 q11EdgeS002G037082E0LogP0 q11EdgeS002G037082E0LogP1 q11EdgeS002G037082E0LogP0_exact hBridge19
theorem q11EdgeS002G037082E0LogP2_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082E0LogP2 := by
  have hBridge1 : q11EdgeS002G037082E0LogP2 = N3.frac (588330238165403473122287760735513536421944881) (793349016488314615614227820511258696383950741041) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP1 = N3.frac (24255519746346468943609) (890701418258843133191929) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793349016488314615614227820511258696383950741041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24255519746346468943609 : Int) * (24255519746346468943609 : Int) * (793349016488314615614227820511258696383950741041 : Int) = (588330238165403473122287760735513536421944881 : Int) * 890701418258843133191929 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP1 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (588330238165403473122287760735513536421944881) (793349016488314615614227820511258696383950741041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793349016488314615614227820511258696383950741041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793349016488314615614227820511258696383950741041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588330238165403473122287760735513536421944881 : Int) * 793349016488314615614227820511258696383950741041 = (588330238165403473122287760735513536421944881 : Int) * 793349016488314615614227820511258696383950741041 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP1 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 1 q11EdgeS002G037082E0LogP1 q11EdgeS002G037082E0LogP2 q11EdgeS002G037082E0LogP1_exact hBridge19
theorem q11EdgeS002G037082E0LogP3_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082E0LogP3 := by
  have hBridge1 : q11EdgeS002G037082E0LogP3 = N3.frac (14270255709193664912485029768758310731468117772633351214605295215529) (706637094160400153700288357085290790131135391595792447204999403230258089) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP2 = N3.frac (588330238165403473122287760735513536421944881) (793349016488314615614227820511258696383950741041) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (793349016488314615614227820511258696383950741041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706637094160400153700288357085290790131135391595792447204999403230258089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588330238165403473122287760735513536421944881 : Int) * (24255519746346468943609 : Int) * (706637094160400153700288357085290790131135391595792447204999403230258089 : Int) = (14270255709193664912485029768758310731468117772633351214605295215529 : Int) * 793349016488314615614227820511258696383950741041 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP2 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (14270255709193664912485029768758310731468117772633351214605295215529) (706637094160400153700288357085290790131135391595792447204999403230258089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706637094160400153700288357085290790131135391595792447204999403230258089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706637094160400153700288357085290790131135391595792447204999403230258089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14270255709193664912485029768758310731468117772633351214605295215529 : Int) * 706637094160400153700288357085290790131135391595792447204999403230258089 = (14270255709193664912485029768758310731468117772633351214605295215529 : Int) * 706637094160400153700288357085290790131135391595792447204999403230258089 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP2 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 2 q11EdgeS002G037082E0LogP2 q11EdgeS002G037082E0LogP3 q11EdgeS002G037082E0LogP2_exact hBridge19
theorem q11EdgeS002G037082E0LogP4_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082E0LogP4 := by
  have hBridge1 : q11EdgeS002G037082E0LogP4 = N3.frac (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161) (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP3 = N3.frac (14270255709193664912485029768758310731468117772633351214605295215529) (706637094160400153700288357085290790131135391595792447204999403230258089) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (706637094160400153700288357085290790131135391595792447204999403230258089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14270255709193664912485029768758310731468117772633351214605295215529 : Int) * (24255519746346468943609 : Int) * (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 : Int) = (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161 : Int) * 706637094160400153700288357085290790131135391595792447204999403230258089 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP3 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161) (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161 : Int) * 629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 = (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161 : Int) * 629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP3 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 3 q11EdgeS002G037082E0LogP3 q11EdgeS002G037082E0LogP4 q11EdgeS002G037082E0LogP3_exact hBridge19
theorem q11EdgeS002G037082E0LogP5_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082E0LogP5 := by
  have hBridge1 : q11EdgeS002G037082E0LogP5 = N3.frac (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049) (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP4 = N3.frac (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161) (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346132469139760373443482631676938837547737243674332915642359696941828759020855914602104161 : Int) * (24255519746346468943609 : Int) * (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 : Int) = (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049 : Int) * 629402661962976095830382917827334476163064759664968957226098576372212647773128856617933041763681 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP4 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049) (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049 : Int) * 560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 = (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049 : Int) * 560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP4 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 4 q11EdgeS002G037082E0LogP4 q11EdgeS002G037082E0LogP5 q11EdgeS002G037082E0LogP4_exact hBridge19
theorem q11EdgeS002G037082E0LogP6_exact : (q11EdgeS002G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082E0LogP6 := by
  have hBridge1 : q11EdgeS002G037082E0LogP6 = N3.frac (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841) (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921) := rfl
  have hBridge2 : q11EdgeS002G037082E0LogP5 = N3.frac (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049) (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649) := rfl
  have hBridge3 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hInt4 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge8 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge10 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge9.trans hBridge8
  have hInt11 : (560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8395622940071117522698354557214397832036475170774464615665159446117488553632479060514758588215453652230253257049 : Int) * (24255519746346468943609 : Int) * (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 : Int) = (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841 : Int) * 560609843666314029118063238548520887215467352544061035076340800076395273035531584442676192262106308435812306425234530649 * 890701418258843133191929 := rfl
  have hBridge15 : (q11EdgeS002G037082E0LogP5 * (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841) (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841 : Int) * 499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 = (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841 : Int) * 499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 := rfl
  have hBridge19 : (q11EdgeS002G037082E0LogP5 * (q11EdgeS002G037082E0LogY ^ 2)) = q11EdgeS002G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0LogY ^ 2) 5 q11EdgeS002G037082E0LogP5 q11EdgeS002G037082E0LogP6 q11EdgeS002G037082E0LogP5_exact hBridge19
def q11EdgeS002G037082E0LogPositive : QI := ⟨((1920136221391 : Rat) / 1099511627776), ((1920136221697 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082E0LogPositive_exact : logPos q11EdgeS002G037082E0LogArgument q11EdgeS002G037082E0LogK = q11EdgeS002G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082E0LogArgument q11EdgeS002G037082E0LogK q11EdgeS002G037082E0LogDown q11EdgeS002G037082E0LogUp q11EdgeS002G037082E0LogY q11EdgeS002G037082E0LogH0 q11EdgeS002G037082E0LogP6 q11EdgeS002G037082E0LogPositive
    q11EdgeS002G037082E0LogDown_exact q11EdgeS002G037082E0LogUp_exact q11EdgeS002G037082E0LogY_exact q11EdgeS002G037082E0LogH0_exact q11EdgeS002G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0LogDown = N3.frac (394013977035) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082E0LogUp = N3.frac (788027954071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082E0LogY = N3.frac (-155741836853) (943769790923) := rfl
  have hBridge7 : q11EdgeS002G037082E0LogH0 = N3.frac (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772) (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785) := rfl
  have hBridge8 : q11EdgeS002G037082E0LogP6 = N3.frac (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841) (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394013977035 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394013977034 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (943769790923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943769790922 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155741836853 : Int) * 1 < (0 : Int) * 943769790923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155741836852 rfl
  have hBridge16 : q11EdgeS002G037082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082E0LogY) = N3.frac (155741836853) (943769790923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155741836853) (943769790923))
  have hInt18 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155741836853 : Int) * (1960439733154975418477691547048928549648957228067394476246745392333893090900553374496795990422981239358240346291900760965772 : Int) * (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) = (-305322485081161036589778038540551403787881807035247263008414004665094654665377882498298612111680494642010810433355431829597813541195516 : Int) * 943769790923 * 1942513108303778110894089121570624874201594376565171486539520872264709621068116940093873006188198358730089641763437648698785 := rfl
  have hBridge22 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0) = N3.frac (-305322485081161036589778038540551403787881807035247263008414004665094654665377882498298612111680494642010810433355431829597813541195516) (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-305322485081161036589778038540551403787881807035247263008414004665094654665377882498298612111680494642010810433355431829597813541195516 : Int) * (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) = (-610644970162322073179556077081102807575763614070494526016828009330189309330755764996597224223360989284021620866710863659195627082391032 : Int) * 1 * 1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) = N3.frac (-610644970162322073179556077081102807575763614070494526016828009330189309330755764996597224223360989284021620866710863659195627082391032) (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471258216128497516519019004000319977085165484403980509900699214734324477564687141230100522813428818530376312018390327694219689331295789137985984987053753083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155741836853 : Int) * (203640198005774388327082468967644301353060918263549485967418762495323224634724449694924450220611380155831393278309749902354298562749841 : Int) * (471258216128497516519019004000319977085165484403980509900699214734324477564687141230100522813428818530376312018390327694219689331295789137985984987053753083 : Int) = (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 943769790923 * 499335982843454233001578432532644516898061120717871352375142201248111815289912951883648308158731622570655736274070695898469516614860521549931921 := rfl
  have hBridge32 : ((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) = N3.frac (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373) (471258216128497516519019004000319977085165484403980509900699214734324477564687141230100522813428818530376312018390327694219689331295789137985984987053753083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (943769790923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155741836853 : Int) * (-155741836853 : Int) * (890701418258843133191929 : Int) = (24255519746346468943609 : Int) * 943769790923 * 943769790923 := rfl
  have hBridge37 : (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) = N3.frac (24255519746346468943609) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082E0LogY ^ 2) = (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogY) := pow_two q11EdgeS002G037082E0LogY
  have hBridge39 : (q11EdgeS002G037082E0LogY ^ 2) = N3.frac (24255519746346468943609) (890701418258843133191929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 890701418258843133191929 - (24255519746346468943609 : Int) * 1) * (890701418258843133191929 : Int) = (866445898512496664248320 : Int) * 1 * 890701418258843133191929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2)) = N3.frac (866445898512496664248320) (890701418258843133191929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (471258216128497516519019004000319977085165484403980509900699214734324477564687141230100522813428818530376312018390327694219689331295789137985984987053753083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (890701418258843133191929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (458424944807028732954561916826976578762389398347081307566472710812615987009187330499500572582734797071334681192476878426303974130398390684912621554646384640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (866445898512496664248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 890701418258843133191929 * (458424944807028732954561916826976578762389398347081307566472710812615987009187330499500572582734797071334681192476878426303974130398390684912621554646384640 : Int) = (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 471258216128497516519019004000319977085165484403980509900699214734324477564687141230100522813428818530376312018390327694219689331295789137985984987053753083 * (866445898512496664248320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))) = N3.frac (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373) (458424944807028732954561916826976578762389398347081307566472710812615987009187330499500572582734797071334681192476878426303974130398390684912621554646384640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (458424944807028732954561916826976578762389398347081307566472710812615987009187330499500572582734797071334681192476878426303974130398390684912621554646384640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * (229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 : Int) = (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 1 * 458424944807028732954561916826976578762389398347081307566472710812615987009187330499500572582734797071334681192476878426303974130398390684912621554646384640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2)))) = N3.frac (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373) (229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G037082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G037082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((788027954071 : Int) * 549755813888 - (394013977035 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788027954070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394013977035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (788027954070 : Int) = (1 : Int) * 1099511627776 * (394013977035 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) / q11EdgeS002G037082E0LogDown) = N3.frac (1) (788027954070) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-610644970162322073179556077081102807575763614070494526016828009330189309330755764996597224223360989284021620866710863659195627082391032 : Int) * 229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 - (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555) * (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) = (-2519480143162937539412217621220526546940236701165132893725519199857672172604129206983738675602975198347594811911433898983353464925395730464654787298701254053 : Int) * 1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 * 229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) = N3.frac (-2519480143162937539412217621220526546940236701165132893725519199857672172604129206983738675602975198347594811911433898983353464925395730464654787298701254053) (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2519480143162937539412217621220526546940236701165132893725519199857672172604129206983738675602975198347594811911433898983353464925395730464654787298701254053 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560) * (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Int) = (1259750344982949982274615547514475916240757682527793271799557913980595988587443112921891790987891465588366220883692050497217583077729302981261088290372155670986387896788331 : Int) * 7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogK : Rat) * L2.lo)) = N3.frac (1259750344982949982274615547514475916240757682527793271799557913980595988587443112921891790987891465588366220883692050497217583077729302981261088290372155670986387896788331) (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-610644970162322073179556077081102807575763614070494526016828009330189309330755764996597224223360989284021620866710863659195627082391032 : Int) * 229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 + (31715298494527930738762345483435294117063580684372092100229745782077784826563125762997129348419177426144654568526197892891695847363038120073690373 : Int) * 1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555) * (1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312 : Int) = (-503896028213945567754674838492442349006701457887787313711392224248501790197399081686114475049032932270385820357177339492124880798908760907738854274767537887 : Int) * 1833285190089043522889498398861237366903701901324164424735044722393859588586763280493709043043549450208748452996127518738199042454128555 * 229212472403514366477280958413488289381194699173540653783236355406307993504593665249750286291367398535667340596238439213151987065199195342456310777323192320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) = N3.frac (-503896028213945567754674838492442349006701457887787313711392224248501790197399081686114475049032932270385820357177339492124880798908760907738854274767537887) (1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788027954070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-503896028213945567754674838492442349006701457887787313711392224248501790197399081686114475049032932270385820357177339492124880798908760907738854274767537887 : Int) * 788027954070 + (1 : Int) * 1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312) * (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) = (-2519480141060129179804172107575377735988230790381632733192364939544968476414464786546599909693055977071716986046573502819912527840485208487458921767553819227 : Int) * 1512802317863194818750054325529022709915885014545368314969359945681632757130318190648351889523024830335404447935173698806803114630314689260211651130333069312 * 788027954070 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) / q11EdgeS002G037082E0LogDown)) = N3.frac (-2519480141060129179804172107575377735988230790381632733192364939544968476414464786546599909693055977071716986046573502819912527840485208487458921767553819227) (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2519480141060129179804172107575377735988230790381632733192364939544968476414464786546599909693055977071716986046573502819912527840485208487458921767553819227 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560) * (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Int) = (1259750345183489414765034701530312320395845794945628078354532711756902543468940002000257427552801781496378907060726978687303185247141737316902750148988236447668590690572949 : Int) * 7564011589315974093750271627645113549579425072726841574846799728408163785651590953241759447615124151677022239675868494034015573151573446301058255651665346560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) / q11EdgeS002G037082E0LogDown)) + ((q11EdgeS002G037082E0LogK : Rat) * L2.hi)) = N3.frac (1259750345183489414765034701530312320395845794945628078354532711756902543468940002000257427552801781496378907060726978687303185247141737316902750148988236447668590690572949) (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1920136221391 : Int) * 721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 ≤ (1259750344982949982274615547514475916240757682527793271799557913980595988587443112921891790987891465588366220883692050497217583077729302981261088290372155670986387896788331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44379249261714187756266626700515553129895488896089215146529331994396245813854269468347881968720321217671186297019320798172906974271495841306348209016851936282900332281856 rfl
  have hInt115 : (1259750344982949982274615547514475916240757682527793271799557913980595988587443112921891790987891465588366220883692050497217583077729302981261088290372155670986387896788331 : Int) * 1099511627776 < ((1920136221391 : Int)+1) * 721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 676981108911272233232795837788955267256936278446177017806237060561619129862452545988210292890815292002259676098826902464043238841727863890468769250439148063717099667718143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogK : Rat) * L2.lo))) = N3.frac (1920136221391) 1099511627776 := root129_rdn_cert (1920136221391 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1920136221697 : Int)-1) * 721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 < (1259750345183489414765034701530312320395845794945628078354532711756902543468940002000257427552801781496378907060726978687303185247141737316902750148988236447668590690572949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524907857316881342573346972091455772387033658235302898236024885343029958574193040405071077283774348908686559052211211894071026970543541258636068494287990379743093062631423 rfl
  have hInt119 : (1259750345183489414765034701530312320395845794945628078354532711756902543468940002000257427552801781496378907060726978687303185247141737316902750148988236447668590690572949 : Int) * 1099511627776 ≤ (1920136221697 : Int) * 721360358172986420989062464489470820386831767342266232952766392556015375676306815456558174859535613219930862395846223262216145815999359731775117459456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196452500856105078415715492398015047999798109106963334716741507212985417102113775051487097575761264311244303343635011368145118845455818473139048965168009620256906937368576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) / q11EdgeS002G037082E0LogDown)) + ((q11EdgeS002G037082E0LogK : Rat) * L2.hi))) = N3.frac (1920136221697) 1099511627776 := root129_rup_cert (1920136221697 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082E0LogPositive.lo = N3.frac (1920136221391) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G037082E0LogPositive.hi = N3.frac (1920136221697) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1920136221391 : Int) * 1099511627776 = (1920136221391 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogK : Rat) * L2.lo))) = q11EdgeS002G037082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1920136221697 : Int) * 1099511627776 = (1920136221697 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082E0LogY * q11EdgeS002G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E0LogY) * q11EdgeS002G037082E0LogP6) / ((1 : Rat) - (q11EdgeS002G037082E0LogY ^ 2))))) + ((q11EdgeS002G037082E0LogUp - q11EdgeS002G037082E0LogDown) / q11EdgeS002G037082E0LogDown)) + ((q11EdgeS002G037082E0LogK : Rat) * L2.hi))) = q11EdgeS002G037082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082E0LogValue : QI := ⟨((1920136221391 : Rat) / 1099511627776), ((1920136221697 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082E0LogValue_exact : logI q11EdgeS002G037082E0LogArgument = q11EdgeS002G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082E0LogArgument q11EdgeS002G037082E0LogK q11EdgeS002G037082E0LogPositive q11EdgeS002G037082E0LogValue q11EdgeS002G037082E0LogK_exact q11EdgeS002G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0LogArgument = N3.frac (145692072812464274089502223521084380271113601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (145692072812464274089502223521084380271113601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145692072812464274089502223521084380271113600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082E0LogPositive.lo = N3.frac (1920136221391) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082E0LogPositive.hi = N3.frac (1920136221697) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082E0LogValue.lo = N3.frac (1920136221391) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082E0LogValue.hi = N3.frac (1920136221697) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1920136221391 : Int) * 1099511627776 = (1920136221391 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082E0LogPositive.lo = q11EdgeS002G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1920136221697 : Int) * 1099511627776 = (1920136221697 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082E0LogPositive.hi = q11EdgeS002G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082E0AtanMagnitude : Rat := ((12025867303023837344449 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082E0AtanReduced : Rat := ((1034692428950000000000 : Rat) / 12025867303023837344449)
def q11EdgeS002G037082E0AtanRatio : Rat := ((1034692428950000000000 : Rat) / 12025867303023837344449)
def q11EdgeS002G037082E0AtanDown : Rat := ((94600774159 : Rat) / 1099511627776)
def q11EdgeS002G037082E0AtanUp : Rat := ((5912548385 : Rat) / 68719476736)
def q11EdgeS002G037082E0AtanIndex : Nat := 0
theorem q11EdgeS002G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082E0AtanArgument = q11EdgeS002G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082E0AtanArgument = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (12025867303023837344449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025867303023837344449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082E0AtanMagnitude = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025867303023837344449 : Int) * 1034692428950000000000 = (12025867303023837344449 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082E0AtanArgument = q11EdgeS002G037082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082E0AtanMagnitude = q11EdgeS002G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G037082E0AtanMagnitude = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (12025867303023837344449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10991174874073837344448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (12025867303023837344449 : Int) = (1034692428950000000000 : Int) * 1 * (12025867303023837344449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082E0AtanMagnitude) = N3.frac (1034692428950000000000) (12025867303023837344449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082E0AtanReduced = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hInt14 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 12025867303023837344449 = (1034692428950000000000 : Int) * 12025867303023837344449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082E0AtanMagnitude) = q11EdgeS002G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082E0AtanIndex_exact : atIdx q11EdgeS002G037082E0AtanReduced = q11EdgeS002G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G037082E0AtanReduced = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12025867303023837344449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12025867303023837344448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 12025867303023837344449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3748327871423837344448 rfl
  have hBridge13 : q11EdgeS002G037082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082E0AtanIndex]
theorem q11EdgeS002G037082E0AtanRatio_exact : (q11EdgeS002G037082E0AtanReduced - (q11EdgeS002G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082E0AtanReduced * ((q11EdgeS002G037082E0AtanIndex : Rat) / 4)) = q11EdgeS002G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G037082E0AtanReduced = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 12025867303023837344449) * (12025867303023837344449 : Int) = (1034692428950000000000 : Int) * 12025867303023837344449 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082E0AtanReduced - ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (12025867303023837344449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12025867303023837344449 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082E0AtanReduced * ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082E0AtanReduced * ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (12025867303023837344449 : Int) = (1034692428950000000000 : Int) * 12025867303023837344449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082E0AtanReduced - ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082E0AtanReduced * ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (12025867303023837344449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082E0AtanRatio = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hInt35 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12025867303023837344449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 12025867303023837344449 = (1034692428950000000000 : Int) * 12025867303023837344449 := rfl
  have hBridge38 : ((q11EdgeS002G037082E0AtanReduced - ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082E0AtanReduced * ((q11EdgeS002G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082E0AtanDown_exact : rdn q11EdgeS002G037082E0AtanRatio = q11EdgeS002G037082E0AtanDown := by
  have hBridge1 : q11EdgeS002G037082E0AtanRatio = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hInt2 : 0 < (12025867303023837344449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94600774159 : Int) * 12025867303023837344449 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2857272099429858706609 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((94600774159 : Int)+1) * 12025867303023837344449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9168595203593978637839 rfl
  have hBridge5 : (rdn q11EdgeS002G037082E0AtanRatio) = N3.frac (94600774159) 1099511627776 := root129_rdn_cert (94600774159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94600774159 : Int) * 1099511627776 = (94600774159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082E0AtanRatio) = q11EdgeS002G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082E0AtanUp_exact : rup q11EdgeS002G037082E0AtanRatio = q11EdgeS002G037082E0AtanUp := by
  have hBridge1 : q11EdgeS002G037082E0AtanRatio = N3.frac (1034692428950000000000) (12025867303023837344449) := rfl
  have hInt2 : 0 < (12025867303023837344449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94600774160 : Int)-1) * 12025867303023837344449 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2857272099429858706608 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (94600774160 : Int) * 12025867303023837344449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9168595203593978637840 rfl
  have hBridge5 : (rup q11EdgeS002G037082E0AtanRatio) = N3.frac (94600774160) 1099511627776 := root129_rup_cert (94600774160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082E0AtanUp = N3.frac (5912548385) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94600774160 : Int) * 68719476736 = (5912548385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082E0AtanRatio) = q11EdgeS002G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082E0AtanH0 : Rat := ((8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G037082E0AtanH1 : Rat := ((2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G037082E0AtanH2 : Rat := ((1217987751059423224667160173587315537056921333631232596935046465936553067493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G037082E0AtanH3 : Rat := ((143860641101299115871725615877577486250553881277055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G037082E0AtanH4 : Rat := ((13217640257517581822352407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082E0AtanP1 : Rat := ((8949306471482122157281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082E0AtanP2 : Rat := ((80090086320511791725167107905243285301312961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082E0AtanP3 : Rat := ((716750727809717962911508904959285118699838868314079393859045819041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082E0AtanP4 : Rat := ((6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082E0AtanP5 : Rat := ((57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082E0AtanP6 : Rat := ((513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082E0AtanH6_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 6 0 = q11EdgeS002G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082E0AtanH5_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 5 1 = q11EdgeS002G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8949306471482122157281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH6)) = q11EdgeS002G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 5 0 q11EdgeS002G037082E0AtanH6 q11EdgeS002G037082E0AtanH5 q11EdgeS002G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_413cb0802fcb774b : q11EdgeS002G037082E0AtanH4 = N3.frac (13217640257517581822352407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanH4_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 4 2 = q11EdgeS002G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH4 = N3.frac (13217640257517581822352407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_413cb0802fcb774b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8949306471482122157281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8949306471482122157281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH5) = N3.frac (-8949306471482122157281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8949306471482122157281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217640257517581822352407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH5)) = N3.frac (13217640257517581822352407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217640257517581822352407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217640257517581822352407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH5)) = q11EdgeS002G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 4 1 q11EdgeS002G037082E0AtanH5 q11EdgeS002G037082E0AtanH4 q11EdgeS002G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_53c52664fff4981a : q11EdgeS002G037082E0AtanH3 = N3.frac (143860641101299115871725615877577486250553881277055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanH3_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 3 3 = q11EdgeS002G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH3 = N3.frac (143860641101299115871725615877577486250553881277055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53c52664fff4981a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH4 = N3.frac (13217640257517581822352407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_413cb0802fcb774b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8949306471482122157281 : Int) * (13217640257517581822352407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-118288713494324718634168937333504670769062925367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH4) = N3.frac (-118288713494324718634168937333504670769062925367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-118288713494324718634168937333504670769062925367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143860641101299115871725615877577486250553881277055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH4)) = N3.frac (143860641101299115871725615877577486250553881277055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143860641101299115871725615877577486250553881277055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143860641101299115871725615877577486250553881277055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH4)) = q11EdgeS002G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 3 2 q11EdgeS002G037082E0AtanH4 q11EdgeS002G037082E0AtanH3 q11EdgeS002G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f523e615fc104a34 : q11EdgeS002G037082E0AtanH2 = N3.frac (1217987751059423224667160173587315537056921333631232596935046465936553067493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanH2_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 2 4 = q11EdgeS002G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH2 = N3.frac (1217987751059423224667160173587315537056921333631232596935046465936553067493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f523e615fc104a34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH3 = N3.frac (143860641101299115871725615877577486250553881277055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_53c52664fff4981a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8949306471482122157281 : Int) * (143860641101299115871725615877577486250553881277055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1287452966399423146812998885505398882305001380714268208645326311846487455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH3) = N3.frac (-1287452966399423146812998885505398882305001380714268208645326311846487455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1287452966399423146812998885505398882305001380714268208645326311846487455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217987751059423224667160173587315537056921333631232596935046465936553067493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH3)) = N3.frac (1217987751059423224667160173587315537056921333631232596935046465936553067493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217987751059423224667160173587315537056921333631232596935046465936553067493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217987751059423224667160173587315537056921333631232596935046465936553067493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH3)) = q11EdgeS002G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 2 3 q11EdgeS002G037082E0AtanH3 q11EdgeS002G037082E0AtanH2 q11EdgeS002G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e47a8cf00c8dcb76 : q11EdgeS002G037082E0AtanH1 = N3.frac (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanH1_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 1 5 = q11EdgeS002G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH1 = N3.frac (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47a8cf00c8dcb76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH2 = N3.frac (1217987751059423224667160173587315537056921333631232596935046465936553067493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f523e615fc104a34
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8949306471482122157281 : Int) * (1217987751059423224667160173587315537056921333631232596935046465936553067493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10900145662742052252124106080978571015388229389747471818519547501245087993141310694175863154366533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH2) = N3.frac (-10900145662742052252124106080978571015388229389747471818519547501245087993141310694175863154366533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10900145662742052252124106080978571015388229389747471818519547501245087993141310694175863154366533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH2)) = N3.frac (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH2)) = q11EdgeS002G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 1 4 q11EdgeS002G037082E0AtanH2 q11EdgeS002G037082E0AtanH1 q11EdgeS002G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_09902342de07d2cb : q11EdgeS002G037082E0AtanH0 = N3.frac (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanH0_exact : hsum (-q11EdgeS002G037082E0AtanDown ^ 2) 0 6 = q11EdgeS002G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge8 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (-8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E0AtanH0 = N3.frac (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09902342de07d2cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E0AtanH1 = N3.frac (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e47a8cf00c8dcb76
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8949306471482122157281 : Int) * (2456164880825909092914125964544854121350735493932186477470313509533418695283498524582345347257378747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21980972263002423580655745306684131838860096404729758035974375231305307973304640506696832477119822671371252355248920706907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH1) = N3.frac (-21980972263002423580655745306684131838860096404729758035974375231305307973304640506696832477119822671371252355248920706907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21980972263002423580655745306684131838860096404729758035974375231305307973304640506696832477119822671371252355248920706907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH1)) = N3.frac (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082E0AtanDown ^ 2)) * q11EdgeS002G037082E0AtanH1)) = q11EdgeS002G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E0AtanDown ^ 2) 0 5 q11EdgeS002G037082E0AtanH1 q11EdgeS002G037082E0AtanH0 q11EdgeS002G037082E0AtanH1_exact hBridge33
theorem q11EdgeS002G037082E0AtanP0_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ca5cf254fd54820 : q11EdgeS002G037082E0AtanP1 = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP1_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP1 = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ca5cf254fd54820
  have hBridge2 : q11EdgeS002G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP0 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8949306471482122157281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8949306471482122157281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP0 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 0 q11EdgeS002G037082E0AtanP0 q11EdgeS002G037082E0AtanP1 q11EdgeS002G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_671f3360ab59474d : q11EdgeS002G037082E0AtanP2 = N3.frac (80090086320511791725167107905243285301312961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP2_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP2 = N3.frac (80090086320511791725167107905243285301312961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_671f3360ab59474d
  have hBridge2 : q11EdgeS002G037082E0AtanP1 = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4ca5cf254fd54820
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8949306471482122157281 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80090086320511791725167107905243285301312961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP1 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (80090086320511791725167107905243285301312961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80090086320511791725167107905243285301312961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80090086320511791725167107905243285301312961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP1 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 1 q11EdgeS002G037082E0AtanP1 q11EdgeS002G037082E0AtanP2 q11EdgeS002G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b320c38bf22f7326 : q11EdgeS002G037082E0AtanP3 = N3.frac (716750727809717962911508904959285118699838868314079393859045819041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP3_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP3 = N3.frac (716750727809717962911508904959285118699838868314079393859045819041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b320c38bf22f7326
  have hBridge2 : q11EdgeS002G037082E0AtanP2 = N3.frac (80090086320511791725167107905243285301312961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_671f3360ab59474d
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80090086320511791725167107905243285301312961 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (716750727809717962911508904959285118699838868314079393859045819041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP2 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (716750727809717962911508904959285118699838868314079393859045819041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (716750727809717962911508904959285118699838868314079393859045819041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (716750727809717962911508904959285118699838868314079393859045819041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP2 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 2 q11EdgeS002G037082E0AtanP2 q11EdgeS002G037082E0AtanP3 q11EdgeS002G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b74bd40b1e16ec55 : q11EdgeS002G037082E0AtanP4 = N3.frac (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP4_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP4 = N3.frac (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b74bd40b1e16ec55
  have hBridge2 : q11EdgeS002G037082E0AtanP3 = N3.frac (716750727809717962911508904959285118699838868314079393859045819041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b320c38bf22f7326
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (716750727809717962911508904959285118699838868314079393859045819041 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP3 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP3 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 3 q11EdgeS002G037082E0AtanP3 q11EdgeS002G037082E0AtanP4 q11EdgeS002G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7a285c0159512652 : q11EdgeS002G037082E0AtanP5 = N3.frac (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP5_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP5 = N3.frac (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a285c0159512652
  have hBridge2 : q11EdgeS002G037082E0AtanP4 = N3.frac (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b74bd40b1e16ec55
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6414421926827030029293252707881327725276283631759634048969194043061948348223270466587521 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP4 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP4 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 4 q11EdgeS002G037082E0AtanP4 q11EdgeS002G037082E0AtanP5 q11EdgeS002G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3672aa4634e515cc : q11EdgeS002G037082E0AtanP6 = N3.frac (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanP6_exact : (q11EdgeS002G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G037082E0AtanP6 = N3.frac (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3672aa4634e515cc
  have hBridge2 : q11EdgeS002G037082E0AtanP5 = N3.frac (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7a285c0159512652
  have hBridge3 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94600774159 : Int) * (94600774159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8949306471482122157281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E0AtanDown ^ 2) = (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanDown) := pow_two q11EdgeS002G037082E0AtanDown
  have hBridge10 : (q11EdgeS002G037082E0AtanDown ^ 2) = N3.frac (8949306471482122157281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57404627660569963275937822460345670531187996002386632487322323302973075632975196687783288733944702054913890401 : Int) * (8949306471482122157281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E0AtanP5 * (q11EdgeS002G037082E0AtanDown ^ 2)) = N3.frac (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E0AtanP5 * (q11EdgeS002G037082E0AtanDown ^ 2)) = q11EdgeS002G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E0AtanDown ^ 2) 5 q11EdgeS002G037082E0AtanP5 q11EdgeS002G037082E0AtanP6 q11EdgeS002G037082E0AtanP5_exact hBridge19
def q11EdgeS002G037082E0AtanSeries : QI := ⟨((13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Rat) / (45045 * 2 ^ 520)), ((13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082E0AtanShifted : QI := ⟨((13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Rat) / (45045 * 2 ^ 520)), ((13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G037082E0AtanPositive : QI := ⟨((4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G037082E0AtanValue : QI := ⟨((816370227069 : Rat) / 549755813888), ((408185113535 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_af7e5f9baa2fc8bf : q11EdgeS002G037082E0AtanSeries.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_29fdb2cd9c0dd70c : q11EdgeS002G037082E0AtanSeries.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanSeries_exact : atser q11EdgeS002G037082E0AtanRatio = q11EdgeS002G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082E0AtanRatio q11EdgeS002G037082E0AtanDown q11EdgeS002G037082E0AtanUp q11EdgeS002G037082E0AtanH0 q11EdgeS002G037082E0AtanP6 q11EdgeS002G037082E0AtanSeries
    q11EdgeS002G037082E0AtanDown_exact q11EdgeS002G037082E0AtanUp_exact q11EdgeS002G037082E0AtanH0_exact q11EdgeS002G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0AtanDown = N3.frac (94600774159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082E0AtanUp = N3.frac (5912548385) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G037082E0AtanH0 = N3.frac (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09902342de07d2cb
  have hBridge7 : q11EdgeS002G037082E0AtanP6 = N3.frac (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3672aa4634e515cc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94600774159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94600774159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (94600774159 : Int) * (8925514855308135839577104185683752012713570475748529713922260295182038702315050098885024316638557763254033238530321143840933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (844360615079804520915127487137082225150478177330816845943060624267328719070903484871392803085547508993070987344086287602238656552850347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) = N3.frac (844360615079804520915127487137082225150478177330816845943060624267328719070903484871392803085547508993070987344086287602238656552850347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94600774159 : Int) * (513731605815760406819209268054646739024598169695145647387134340677475796694975665285706328919832084438438199721129963437822518159681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) = N3.frac (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat)) = N3.frac (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((844360615079804520915127487137082225150478177330816845943060624267328719070903484871392803085547508993070987344086287602238656552850347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) - ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat))) = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((844360615079804520915127487137082225150478177330816845943060624267328719070903484871392803085547508993070987344086287602238656552850347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48599407620117161208357979510197329428991823397055231267082144204623254901329991521693880632942005436162910470497152451469375279148658580483279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13270001532263814681452996535679150581945777842994052187591803181230213599853348915804791176417258834736770068874791330095021537820272769696367320579138694921671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) + ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat))) = N3.frac (13270001532263814681452996535679150581945777842994052187591803181230213599853348915804791176417258834736770068874791330095021537820272769696367320579138694921671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5912548385 : Int) * 1099511627776 - (94600774159 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G037082E0AtanUp - q11EdgeS002G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13270001532263814681452996535679150581945777842994052187591803181230213599853348915804791176417258834736770068874791330095021537820272769696367320579138694921671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) + ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G037082E0AtanUp - q11EdgeS002G037082E0AtanDown)) = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082E0AtanSeries.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af7e5f9baa2fc8bf
  have hBridge52 : q11EdgeS002G037082E0AtanSeries.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29fdb2cd9c0dd70c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) - ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat))) = q11EdgeS002G037082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanH0) + ((q11EdgeS002G037082E0AtanDown * q11EdgeS002G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G037082E0AtanUp - q11EdgeS002G037082E0AtanDown)) = q11EdgeS002G037082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11e8bf63e775e382 : q11EdgeS002G037082E0AtanShifted.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3251c151f199e8a : q11EdgeS002G037082E0AtanShifted.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanShifted_exact : atanS q11EdgeS002G037082E0AtanReduced = q11EdgeS002G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082E0AtanReduced q11EdgeS002G037082E0AtanRatio q11EdgeS002G037082E0AtanIndex q11EdgeS002G037082E0AtanSeries q11EdgeS002G037082E0AtanShifted
    q11EdgeS002G037082E0AtanIndex_exact q11EdgeS002G037082E0AtanRatio_exact q11EdgeS002G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0AtanSeries.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af7e5f9baa2fc8bf
  have hBridge5 : q11EdgeS002G037082E0AtanSeries.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29fdb2cd9c0dd70c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082E0AtanSeries.lo) = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082E0AtanSeries.hi) = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082E0AtanShifted.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e8bf63e775e382
  have hBridge17 : q11EdgeS002G037082E0AtanShifted.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3251c151f199e8a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082E0AtanSeries.lo) = q11EdgeS002G037082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082E0AtanSeries.hi) = q11EdgeS002G037082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_885fa85463eda6d5 : q11EdgeS002G037082E0AtanPositive.lo = N3.frac (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18be7fc8e11efc39 : q11EdgeS002G037082E0AtanPositive.hi = N3.frac (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E0AtanPositive_exact : atanP q11EdgeS002G037082E0AtanMagnitude = q11EdgeS002G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082E0AtanMagnitude q11EdgeS002G037082E0AtanReduced q11EdgeS002G037082E0AtanShifted q11EdgeS002G037082E0AtanPositive
    q11EdgeS002G037082E0AtanReduced_exact q11EdgeS002G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0AtanMagnitude = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (12025867303023837344449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10991174874073837344448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082E0AtanShifted.lo = N3.frac (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e8bf63e775e382
  have hBridge24 : q11EdgeS002G037082E0AtanShifted.hi = N3.frac (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3251c151f199e8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13270001532404433844901980405741734629161811019236497790928146806720664325099673785779927518775578023149265064715685734207385299148598223760840861390760535899591 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082E0AtanShifted.hi) = N3.frac (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13270001532263477887558189123751976661147772175501109274255661588477532720594010876648324959576013496143983780777118721125460992553784086925682820375175945798201 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082E0AtanShifted.lo) = N3.frac (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082E0AtanPositive.lo = N3.frac (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885fa85463eda6d5
  have hBridge46 : q11EdgeS002G037082E0AtanPositive.hi = N3.frac (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18be7fc8e11efc39
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082E0AtanShifted.hi) = q11EdgeS002G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082E0AtanShifted.lo) = q11EdgeS002G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082E0AtanValue_exact : atanI q11EdgeS002G037082E0AtanArgument = q11EdgeS002G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082E0AtanArgument q11EdgeS002G037082E0AtanMagnitude q11EdgeS002G037082E0AtanPositive q11EdgeS002G037082E0AtanValue
    q11EdgeS002G037082E0AtanMagnitude_exact q11EdgeS002G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0AtanArgument = N3.frac (12025867303023837344449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (12025867303023837344449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025867303023837344449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082E0AtanPositive.lo = N3.frac (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_885fa85463eda6d5
  have hBridge10 : q11EdgeS002G037082E0AtanPositive.hi = N3.frac (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18be7fc8e11efc39
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632740454138 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 376062196551314419935674296808644188784377494437059247767659098956177593848997292829855997730661706987940131303342617014676725648952447478049174599760492480112748749737951232 rfl
  have hInt13 : (4379169402889585617895724775573428075686846893382612999586281692562293962966234272290750281970558028632653643231574293690407176955231517657759696706232469574020336760149905557 : Int) * 1099511627776 < ((1632740454138 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2572935402102319790759208301063339887447595324843137821077838094561629343331974013664482028445745348189293682427176250957527100773235703123694495905508345919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G037082E0AtanPositive.lo) = N3.frac (1632740454138) 1099511627776 := root129_rdn_cert (1632740454138 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632740454140 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 383125292664431705330503205398492571023183886947059918525147991002853250243629594348143130417746219998024296586115976840705363814011164753037305456905152185878453218101428223 rfl
  have hInt17 : (4379169402892274139435734337274081461889514857316022536145429327087221475801185614404800852285727040114414298281328533042715547306286420210571575690477820996382349485234843499 : Int) * 1099511627776 ≤ (1632740454140 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2565872305989202505364379392473491505208788932333137150320349202514953686937341712146194895758660835179209517144402891131498462608176985848706365048363686214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G037082E0AtanPositive.hi) = N3.frac (1632740454140) 1099511627776 := root129_rup_cert (1632740454140 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082E0AtanValue.lo = N3.frac (816370227069) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082E0AtanValue.hi = N3.frac (408185113535) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632740454138 : Int) * 549755813888 = (816370227069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082E0AtanPositive.lo) = q11EdgeS002G037082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632740454140 : Int) * 274877906944 = (408185113535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082E0AtanPositive.hi) = q11EdgeS002G037082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082E0 : EV := ⟨⟨((2470813963 : Rat) / 1099511627776), ((2470814329 : Rat) / 1099511627776)⟩, ⟨((1920136221391 : Rat) / 2199023255552), ((1920136221697 : Rat) / 2199023255552)⟩, ⟨((816370227069 : Rat) / 549755813888), ((408185113535 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G037082E0AtU_exact : edge q11EdgeS002G037082E0U q11EdgeS002G037082Y = q11EdgeS002G037082E0 := by
  refine q11Edge082_exact q11EdgeS002G037082E0U q11EdgeS002G037082Y q11EdgeS002G037082E0LogArgument q11EdgeS002G037082E0AtanArgument q11EdgeS002G037082E0LogValue q11EdgeS002G037082E0AtanValue q11EdgeS002G037082E0
    q11EdgeS002G037082E0LogArgument_exact q11EdgeS002G037082E0AtanArgument_exact q11EdgeS002G037082E0LogValue_exact q11EdgeS002G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E0U = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (12025867303023837344449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12025867303023837344449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082E0LogValue.lo = N3.frac (1920136221391) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082E0LogValue.hi = N3.frac (1920136221697) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1920136221391 : Int) * (2199023255552 : Int) = (1920136221391 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) = N3.frac (1920136221391) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1920136221697 : Int) * (2199023255552 : Int) = (1920136221697 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) = N3.frac (1920136221697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082E0AtanValue.lo = N3.frac (816370227069) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082E0AtanValue.hi = N3.frac (408185113535) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1920136221391 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278887034161 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-278887034161) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12025867303023837344449 : Int) * (-278887034161 : Int) * (11084902850794854253994977525760000 : Int) = (-3353858465354061864078655786722289 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3353858465354061864078655786722289) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (816370227069 : Int) * (4330040176091739942966788096 : Int) = (1319831395575760389449296875 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.lo) = N3.frac (1319831395575760389449296875) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3353858465354061864078655786722289 : Int) * 4330040176091739942966788096 + (1319831395575760389449296875 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (24909907319884732911544213277711 : Int) * 11084902850794854253994977525760000 * 4330040176091739942966788096 := rfl
  have hBridge57 : ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.lo)) = N3.frac (24909907319884732911544213277711) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1920136221697 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-278887033855 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-278887033855) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12025867303023837344449 : Int) * (-278887033855 : Int) * (2216980570158970850798995505152000 : Int) = (-670771692334829293870672311864179 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (-670771692334829293870672311864179) (2216980570158970850798995505152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (408185113535 : Int) * (2165020088045869971483394048 : Int) = (659915697788688548184765625 : Int) * 1008166041246554801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.hi) = N3.frac (659915697788688548184765625) (2165020088045869971483394048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2216980570158970850798995505152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-670771692334829293870672311864179 : Int) * 2165020088045869971483394048 + (659915697788688548184765625 : Int) * 2216980570158970850798995505152000) * (2216980570158970850798995505152000 : Int) = (4981982200787779470527688135821 : Int) * 2216980570158970850798995505152000 * 2165020088045869971483394048 := rfl
  have hBridge77 : ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.hi)) = N3.frac (4981982200787779470527688135821) (2216980570158970850798995505152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2470813963 : Int) * 11084902850794854253994977525760000 ≤ (24909907319884732911544213277711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2793328676942238760250333762420736 rfl
  have hInt80 : (24909907319884732911544213277711 : Int) * 1099511627776 < ((2470813963 : Int)+1) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8291574173852615493744643763339263 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.lo))) = N3.frac (2470813963) 1099511627776 := root129_rdn_cert (2470813963 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2216980570158970850798995505152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2470814329 : Int)-1) * 2216980570158970850798995505152000 < (4981982200787779470527688135821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492835859279905457757471266308095 rfl
  have hInt84 : (4981982200787779470527688135821 : Int) * 1099511627776 ≤ (2470814329 : Int) * 2216980570158970850798995505152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 724144710879065393041524238843904 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.hi))) = N3.frac (2470814329) 1099511627776 := root129_rup_cert (2470814329 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082E0.g.lo = N3.frac (2470813963) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2470813963 : Int) * 1099511627776 = (2470813963 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.lo))) = q11EdgeS002G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082E0.g.hi = N3.frac (2470814329) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2470814329 : Int) * 1099511627776 = (2470814329 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E0AtanValue.hi))) = q11EdgeS002G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082E0.l.lo = N3.frac (1920136221391) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1920136221391 : Int) * 2199023255552 = (1920136221391 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.lo) = q11EdgeS002G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082E0.l.hi = N3.frac (1920136221697) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1920136221697 : Int) * 2199023255552 = (1920136221697 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E0LogValue.hi) = q11EdgeS002G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082E0.a.lo = N3.frac (816370227069) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816370227069 : Int) * 549755813888 = (816370227069 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082E0AtanValue.lo = q11EdgeS002G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082E0.a.hi = N3.frac (408185113535) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408185113535 : Int) * 274877906944 = (408185113535 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G037082E0AtanValue.hi = q11EdgeS002G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082E0_exact : edge (q11EdgeS002G037082X) q11EdgeS002G037082Y = q11EdgeS002G037082E0 := by
  rw [q11EdgeS002G037082E0U_exact]
  exact q11EdgeS002G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
