/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P08U : Rat := ((57167296680990959239 : Rat) / 50466150063568805000)
def q11EdgeS003G005082P08LogArgument : Rat := ((3390326687230498459053382053253359459121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082P08AtanArgument : Rat := ((8166756668712994177 : Rat) / 1579375215000000000)
theorem q11EdgeS003G005082P08U_exact : q11EdgeS003G005082X - pinnedEdge 8 = q11EdgeS003G005082P08U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (40 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (57167296680990959239 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 8) = N3.frac (57167296680990959239) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P08U = N3.frac (57167296680990959239) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57167296680990959239 : Int) * 50466150063568805000 = (57167296680990959239 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 8) = q11EdgeS003G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P08LogArgument_exact : q11EdgeS003G005082P08U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P08LogArgument := by
  have hBridge1 : q11EdgeS003G005082P08U = N3.frac (57167296680990959239) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57167296680990959239 : Int) * (57167296680990959239 : Int) * (2546832302238645700942492969128025000000 : Int) = (3268099809812439944028382053253359459121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082P08U * q11EdgeS003G005082P08U) = N3.frac (3268099809812439944028382053253359459121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08U ^ 2) = (q11EdgeS003G005082P08U * q11EdgeS003G005082P08U) := pow_two q11EdgeS003G005082P08U
  have hBridge8 : (q11EdgeS003G005082P08U ^ 2) = N3.frac (3268099809812439944028382053253359459121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3268099809812439944028382053253359459121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P08U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P08LogArgument = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 = (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P08U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P08AtanArgument_exact : q11EdgeS003G005082P08U / q11EdgeS003G005082Y = q11EdgeS003G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P08U = N3.frac (57167296680990959239) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57167296680990959239 : Int) * 10093230012713761 * (1579375215000000000 : Int) = (8166756668712994177 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P08U / q11EdgeS003G005082Y) = N3.frac (8166756668712994177) (1579375215000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P08AtanArgument = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hInt10 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8166756668712994177 : Int) * 1579375215000000000 = (8166756668712994177 : Int) * 1579375215000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P08U / q11EdgeS003G005082Y) = q11EdgeS003G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P08LogK : Int := 0
def q11EdgeS003G005082P08LogDown : Rat := ((1463662766995 : Rat) / 1099511627776)
def q11EdgeS003G005082P08LogUp : Rat := ((365915691749 : Rat) / 274877906944)
def q11EdgeS003G005082P08LogY : Rat := ((364151139219 : Rat) / 2563174394771)
theorem q11EdgeS003G005082P08LogK_exact : logRed q11EdgeS003G005082P08LogArgument = q11EdgeS003G005082P08LogK := by
  have hBridge1 : q11EdgeS003G005082P08LogArgument = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (488034168862825239142700434979587347281 : Int) * 3390326687230498459053382053253359459121 + (-649667928870548586322180163695313290294 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P08LogArgument.num = (3390326687230498459053382053253359459121 : Int) ∧ q11EdgeS003G005082P08LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (488034168862825239142700434979587347281) (-649667928870548586322180163695313290294) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3390326687230498459053382053253359459121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3390326687230498459053382053253359459121 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3390326687230498459053382053253359459121 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5093664604477291401884985938256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3390326687230498459053382053253359459121 : Int) * 1 * (5093664604477291401884985938256050000000 : Int) = (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P08LogArgument / pow2z (1 : Int)) = N3.frac (3390326687230498459053382053253359459121) (5093664604477291401884985938256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5093664604477291401884985938256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093664604477291401884985938256049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3390326687230498459053382053253359459121 : Int) * 3 ≤ (4 : Int) * 5093664604477291401884985938256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10203678356217670230379797593264121622637 rfl
  have hBridge42 : (q11EdgeS003G005082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (5093664604477291401884985938256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093664604477291401884985938256049999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3390326687230498459053382053253359459121 : Int) * 3 < (2 : Int) * 5093664604477291401884985938256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16349147263087426609825716752021622636 rfl
  have hBridge46 : (q11EdgeS003G005082P08LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3390326687230498459053382053253359459121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS003G005082P08LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS003G005082P08LogDown_exact : rdn (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK) = q11EdgeS003G005082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogArgument = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3390326687230498459053382053253359459121 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK) = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2546832302238645700942492969128025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1463662766995 : Int) * 2546832302238645700942492969128025000000 ≤ (3390326687230498459053382053253359459121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2356694562693246883368191539042765144896 rfl
  have hInt18 : (3390326687230498459053382053253359459121 : Int) * 1099511627776 < ((1463662766995 : Int)+1) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190137739545398817574301430085259855103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK)) = N3.frac (1463662766995) 1099511627776 := root129_rdn_cert (1463662766995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P08LogDown = N3.frac (1463662766995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463662766995 : Int) * 1099511627776 = (1463662766995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK)) = q11EdgeS003G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P08LogUp_exact : rup (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK) = q11EdgeS003G005082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogArgument = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3390326687230498459053382053253359459121 : Int) * 1 * (2546832302238645700942492969128025000000 : Int) = (3390326687230498459053382053253359459121 : Int) * 2546832302238645700942492969128025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK) = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2546832302238645700942492969128025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1463662766996 : Int)-1) * 2546832302238645700942492969128025000000 < (3390326687230498459053382053253359459121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2356694562693246883368191539042765144895 rfl
  have hInt18 : (3390326687230498459053382053253359459121 : Int) * 1099511627776 ≤ (1463662766996 : Int) * 2546832302238645700942492969128025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190137739545398817574301430085259855104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK)) = N3.frac (1463662766996) 1099511627776 := root129_rup_cert (1463662766996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P08LogUp = N3.frac (365915691749) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463662766996 : Int) * 274877906944 = (365915691749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P08LogArgument / pow2z q11EdgeS003G005082P08LogK)) = q11EdgeS003G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P08LogY_exact : logCoordinate q11EdgeS003G005082P08LogDown = q11EdgeS003G005082P08LogY := by
  have hBridge1 : q11EdgeS003G005082P08LogDown = N3.frac (1463662766995) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1463662766995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364151139219 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P08LogDown - (1 : Rat)) = N3.frac (364151139219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1463662766995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2563174394771 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P08LogDown + (1 : Rat)) = N3.frac (2563174394771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364151139219 : Int) * 1099511627776 * (2563174394771 : Int) = (364151139219 : Int) * 1099511627776 * (2563174394771 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P08LogDown - (1 : Rat)) / (q11EdgeS003G005082P08LogDown + (1 : Rat))) = N3.frac (364151139219) (2563174394771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P08LogDown = ((q11EdgeS003G005082P08LogDown - (1 : Rat)) / (q11EdgeS003G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P08LogDown = N3.frac (364151139219) (2563174394771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt23 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (364151139219 : Int) * 2563174394771 = (364151139219 : Int) * 2563174394771 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P08LogDown = q11EdgeS003G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P08LogH0 : Rat := ((677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156 : Rat) / 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055)
def q11EdgeS003G005082P08LogH1 : Rat := ((103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223 : Rat) / 307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565)
def q11EdgeS003G005082P08LogH2 : Rat := ((3165021639840290642250305192830630970902235646121482266053814239764568251296 : Rat) / 15596660736168796565491503406093224096773471481257851985414447181668346966655)
def q11EdgeS003G005082P08LogH3 : Rat := ((482370816343472001481825281466133001308579417082791 : Rat) / 3323558665336313196855837140594590313863169214763037)
def q11EdgeS003G005082P08LogH4 : Rat := ((73461947227856963352936500 : Rat) / 650416434822958533062101659)
def q11EdgeS003G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P08LogP1 : Rat := ((132606052194495519929961 : Rat) / 6569862978009682152142441)
def q11EdgeS003G005082P08LogP2 : Rat := ((17584365078609270097027396720769856554345461521 : Rat) / 43163099549822249309816066760968705374846353438481)
def q11EdgeS003G005082P08LogP3 : Rat := ((2331793233421125186770819533580116389404801308354553906957084140530681 : Rat) / 283575649748523573918027334656240438123154026931960945189353585121242672121)
def q11EdgeS003G005082P08LogP4 : Rat := ((309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441 : Rat) / 1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361)
def q11EdgeS003G005082P08LogP5 : Rat := ((41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801 : Rat) / 12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201)
def q11EdgeS003G005082P08LogP6 : Rat := ((5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761 : Rat) / 80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641)
theorem q11EdgeS003G005082P08LogH6_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 6 0 = q11EdgeS003G005082P08LogH6 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P08LogH5_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 5 1 = q11EdgeS003G005082P08LogH5 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6569862978009682152142441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH6)) = q11EdgeS003G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 5 0 q11EdgeS003G005082P08LogH6 q11EdgeS003G005082P08LogH5 q11EdgeS003G005082P08LogH6_exact hBridge32
theorem q11EdgeS003G005082P08LogH4_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 4 2 = q11EdgeS003G005082P08LogH4 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH4 = N3.frac (73461947227856963352936500) (650416434822958533062101659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72268492758106503673566851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (1 : Int) * (72268492758106503673566851 : Int) = (132606052194495519929961 : Int) * 6569862978009682152142441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH5) = N3.frac (132606052194495519929961) (72268492758106503673566851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72268492758106503673566851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (650416434822958533062101659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72268492758106503673566851 + (132606052194495519929961 : Int) * 9) * (650416434822958533062101659 : Int) = (73461947227856963352936500 : Int) * 9 * 72268492758106503673566851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH5)) = N3.frac (73461947227856963352936500) (650416434822958533062101659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (650416434822958533062101659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (650416434822958533062101659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73461947227856963352936500 : Int) * 650416434822958533062101659 = (73461947227856963352936500 : Int) * 650416434822958533062101659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH5)) = q11EdgeS003G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 4 1 q11EdgeS003G005082P08LogH5 q11EdgeS003G005082P08LogH4 q11EdgeS003G005082P08LogH5_exact hBridge32
theorem q11EdgeS003G005082P08LogH3_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 3 3 = q11EdgeS003G005082P08LogH3 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH3 = N3.frac (482370816343472001481825281466133001308579417082791) (3323558665336313196855837140594590313863169214763037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH4 = N3.frac (73461947227856963352936500) (650416434822958533062101659) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (650416434822958533062101659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474794095048044742407976734370655759123309887823291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (73461947227856963352936500 : Int) * (474794095048044742407976734370655759123309887823291 : Int) = (1082388756489608439121221013639606026467075608500 : Int) * 6569862978009682152142441 * 650416434822958533062101659 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH4) = N3.frac (1082388756489608439121221013639606026467075608500) (474794095048044742407976734370655759123309887823291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474794095048044742407976734370655759123309887823291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3323558665336313196855837140594590313863169214763037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474794095048044742407976734370655759123309887823291 + (1082388756489608439121221013639606026467075608500 : Int) * 7) * (3323558665336313196855837140594590313863169214763037 : Int) = (482370816343472001481825281466133001308579417082791 : Int) * 7 * 474794095048044742407976734370655759123309887823291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH4)) = N3.frac (482370816343472001481825281466133001308579417082791) (3323558665336313196855837140594590313863169214763037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3323558665336313196855837140594590313863169214763037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3323558665336313196855837140594590313863169214763037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (482370816343472001481825281466133001308579417082791 : Int) * 3323558665336313196855837140594590313863169214763037 = (482370816343472001481825281466133001308579417082791 : Int) * 3323558665336313196855837140594590313863169214763037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH4)) = q11EdgeS003G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 3 2 q11EdgeS003G005082P08LogH4 q11EdgeS003G005082P08LogH3 q11EdgeS003G005082P08LogH4_exact hBridge32
theorem q11EdgeS003G005082P08LogH2_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 2 4 = q11EdgeS003G005082P08LogH2 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH2 = N3.frac (3165021639840290642250305192830630970902235646121482266053814239764568251296) (15596660736168796565491503406093224096773471481257851985414447181668346966655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH3 = N3.frac (482370816343472001481825281466133001308579417082791) (3323558665336313196855837140594590313863169214763037) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3323558665336313196855837140594590313863169214763037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3119332147233759313098300681218644819354694296251570397082889436333669393331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (482370816343472001481825281466133001308579417082791 : Int) * (3119332147233759313098300681218644819354694296251570397082889436333669393331 : Int) = (9137898521306265830400902322397230309508269973982373794184960686179771593 : Int) * 6569862978009682152142441 * 3323558665336313196855837140594590313863169214763037 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH3) = N3.frac (9137898521306265830400902322397230309508269973982373794184960686179771593) (3119332147233759313098300681218644819354694296251570397082889436333669393331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3119332147233759313098300681218644819354694296251570397082889436333669393331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15596660736168796565491503406093224096773471481257851985414447181668346966655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3119332147233759313098300681218644819354694296251570397082889436333669393331 + (9137898521306265830400902322397230309508269973982373794184960686179771593 : Int) * 5) * (15596660736168796565491503406093224096773471481257851985414447181668346966655 : Int) = (3165021639840290642250305192830630970902235646121482266053814239764568251296 : Int) * 5 * 3119332147233759313098300681218644819354694296251570397082889436333669393331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH3)) = N3.frac (3165021639840290642250305192830630970902235646121482266053814239764568251296) (15596660736168796565491503406093224096773471481257851985414447181668346966655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15596660736168796565491503406093224096773471481257851985414447181668346966655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15596660736168796565491503406093224096773471481257851985414447181668346966655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3165021639840290642250305192830630970902235646121482266053814239764568251296 : Int) * 15596660736168796565491503406093224096773471481257851985414447181668346966655 = (3165021639840290642250305192830630970902235646121482266053814239764568251296 : Int) * 15596660736168796565491503406093224096773471481257851985414447181668346966655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH3)) = q11EdgeS003G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 2 3 q11EdgeS003G005082P08LogH3 q11EdgeS003G005082P08LogH2 q11EdgeS003G005082P08LogH3_exact hBridge32
theorem q11EdgeS003G005082P08LogH1_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 1 5 = q11EdgeS003G005082P08LogH1 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH1 = N3.frac (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223) (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH2 = N3.frac (3165021639840290642250305192830630970902235646121482266053814239764568251296) (15596660736168796565491503406093224096773471481257851985414447181668346966655) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15596660736168796565491503406093224096773471481257851985414447181668346966655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (3165021639840290642250305192830630970902235646121482266053814239764568251296 : Int) * (102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855 : Int) = (419701024769369382031672462199201640065997064218909504273321919964773257403177727464435598167479456 : Int) * 6569862978009682152142441 * 15596660736168796565491503406093224096773471481257851985414447181668346966655 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH2) = N3.frac (419701024769369382031672462199201640065997064218909504273321919964773257403177727464435598167479456) (102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855 + (419701024769369382031672462199201640065997064218909504273321919964773257403177727464435598167479456 : Int) * 3) * (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 : Int) = (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223 : Int) * 3 * 102467923951132611356597802739177558852321007095797131024795886250557447165948588818513913651837304855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH2)) = N3.frac (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223) (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223 : Int) * 307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 = (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223 : Int) * 307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH2)) = q11EdgeS003G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 1 4 q11EdgeS003G005082P08LogH2 q11EdgeS003G005082P08LogH1 q11EdgeS003G005082P08LogH2_exact hBridge32
theorem q11EdgeS003G005082P08LogH0_exact : hsum (q11EdgeS003G005082P08LogY ^ 2) 0 6 = q11EdgeS003G005082P08LogH0 := by
  have hBridge1 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt2 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge6 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge8 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P08LogH0 = N3.frac (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156) (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P08LogH1 = N3.frac (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223) (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565) := rfl
  have hInt19 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (132606052194495519929961 : Int) * (103727027025440719502692820125775163772518998288453859537615852010451766938158122000907220446339743223 : Int) * (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) = (4584943853238479808464568989546908934969057970086233694658089637790935459651353965623495799297008268379908412660890561468101 : Int) * 6569862978009682152142441 * 307403771853397834069793408217532676556963021287391393074387658751672341497845766455541740955511914565 := rfl
  have hBridge23 : ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH1) = N3.frac (4584943853238479808464568989546908934969057970086233694658089637790935459651353965623495799297008268379908412660890561468101) (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 + (4584943853238479808464568989546908934969057970086233694658089637790935459651353965623495799297008268379908412660890561468101 : Int) * 1) * (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) = (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156 : Int) * 1 * 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH1)) = N3.frac (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156) (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156 : Int) * 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 = (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156 : Int) * 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P08LogY ^ 2) * q11EdgeS003G005082P08LogH1)) = q11EdgeS003G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 0 5 q11EdgeS003G005082P08LogH1 q11EdgeS003G005082P08LogH0 q11EdgeS003G005082P08LogH1_exact hBridge32
theorem q11EdgeS003G005082P08LogP0_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P08LogP0 := by
  have hBridge1 : q11EdgeS003G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P08LogP1_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P08LogP1 := by
  have hBridge1 : q11EdgeS003G005082P08LogP1 = N3.frac (132606052194495519929961) (6569862978009682152142441) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (132606052194495519929961 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 1 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP0 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132606052194495519929961 : Int) * 6569862978009682152142441 = (132606052194495519929961 : Int) * 6569862978009682152142441 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP0 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 0 q11EdgeS003G005082P08LogP0 q11EdgeS003G005082P08LogP1 q11EdgeS003G005082P08LogP0_exact hBridge19
theorem q11EdgeS003G005082P08LogP2_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P08LogP2 := by
  have hBridge1 : q11EdgeS003G005082P08LogP2 = N3.frac (17584365078609270097027396720769856554345461521) (43163099549822249309816066760968705374846353438481) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP1 = N3.frac (132606052194495519929961) (6569862978009682152142441) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43163099549822249309816066760968705374846353438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132606052194495519929961 : Int) * (132606052194495519929961 : Int) * (43163099549822249309816066760968705374846353438481 : Int) = (17584365078609270097027396720769856554345461521 : Int) * 6569862978009682152142441 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP1 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (17584365078609270097027396720769856554345461521) (43163099549822249309816066760968705374846353438481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43163099549822249309816066760968705374846353438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43163099549822249309816066760968705374846353438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17584365078609270097027396720769856554345461521 : Int) * 43163099549822249309816066760968705374846353438481 = (17584365078609270097027396720769856554345461521 : Int) * 43163099549822249309816066760968705374846353438481 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP1 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 1 q11EdgeS003G005082P08LogP1 q11EdgeS003G005082P08LogP2 q11EdgeS003G005082P08LogP1_exact hBridge19
theorem q11EdgeS003G005082P08LogP3_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P08LogP3 := by
  have hBridge1 : q11EdgeS003G005082P08LogP3 = N3.frac (2331793233421125186770819533580116389404801308354553906957084140530681) (283575649748523573918027334656240438123154026931960945189353585121242672121) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP2 = N3.frac (17584365078609270097027396720769856554345461521) (43163099549822249309816066760968705374846353438481) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (43163099549822249309816066760968705374846353438481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (283575649748523573918027334656240438123154026931960945189353585121242672121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17584365078609270097027396720769856554345461521 : Int) * (132606052194495519929961 : Int) * (283575649748523573918027334656240438123154026931960945189353585121242672121 : Int) = (2331793233421125186770819533580116389404801308354553906957084140530681 : Int) * 43163099549822249309816066760968705374846353438481 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP2 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (2331793233421125186770819533580116389404801308354553906957084140530681) (283575649748523573918027334656240438123154026931960945189353585121242672121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (283575649748523573918027334656240438123154026931960945189353585121242672121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (283575649748523573918027334656240438123154026931960945189353585121242672121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2331793233421125186770819533580116389404801308354553906957084140530681 : Int) * 283575649748523573918027334656240438123154026931960945189353585121242672121 = (2331793233421125186770819533580116389404801308354553906957084140530681 : Int) * 283575649748523573918027334656240438123154026931960945189353585121242672121 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP2 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 2 q11EdgeS003G005082P08LogP2 q11EdgeS003G005082P08LogP3 q11EdgeS003G005082P08LogP2_exact hBridge19
theorem q11EdgeS003G005082P08LogP4_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P08LogP4 := by
  have hBridge1 : q11EdgeS003G005082P08LogP4 = N3.frac (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441) (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP3 = N3.frac (2331793233421125186770819533580116389404801308354553906957084140530681) (283575649748523573918027334656240438123154026931960945189353585121242672121) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (283575649748523573918027334656240438123154026931960945189353585121242672121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2331793233421125186770819533580116389404801308354553906957084140530681 : Int) * (132606052194495519929961 : Int) * (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 : Int) = (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441 : Int) * 283575649748523573918027334656240438123154026931960945189353585121242672121 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP3 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441) (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441 : Int) * 1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 = (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441 : Int) * 1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP3 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 3 q11EdgeS003G005082P08LogP3 q11EdgeS003G005082P08LogP4 q11EdgeS003G005082P08LogP3_exact hBridge19
theorem q11EdgeS003G005082P08LogP5_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P08LogP5 := by
  have hBridge1 : q11EdgeS003G005082P08LogP5 = N3.frac (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801) (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP4 = N3.frac (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441) (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309209895217813201718847663063046139153046100850723558990330688973391888788312660930491633441 : Int) * (132606052194495519929961 : Int) * (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 : Int) = (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801 : Int) * 1863053162747865661029050958894137433678563765378129654996288840919226312108156160336616611851587361 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP4 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801) (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801 : Int) * 12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 = (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801 : Int) * 12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP4 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 4 q11EdgeS003G005082P08LogP4 q11EdgeS003G005082P08LogP5 q11EdgeS003G005082P08LogP4_exact hBridge19
theorem q11EdgeS003G005082P08LogP6_exact : (q11EdgeS003G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P08LogP6 := by
  have hBridge1 : q11EdgeS003G005082P08LogP6 = N3.frac (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761) (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641) := rfl
  have hBridge2 : q11EdgeS003G005082P08LogP5 = N3.frac (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801) (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201) := rfl
  have hBridge3 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hInt4 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge8 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge10 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge9.trans hBridge8
  have hInt11 : (12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41003103504307828091293342668228526799973647353099664929890583963792646396755556156264788341057208574845980805425801 : Int) * (132606052194495519929961 : Int) * (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 : Int) = (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761 : Int) * 12240004000001049719083440005874625827191124272547657794952722473449364230503858437303775619490653198402801135079232827288201 * 6569862978009682152142441 := rfl
  have hBridge15 : (q11EdgeS003G005082P08LogP5 * (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761) (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761 : Int) * 80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 = (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761 : Int) * 80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 := rfl
  have hBridge19 : (q11EdgeS003G005082P08LogP5 * (q11EdgeS003G005082P08LogY ^ 2)) = q11EdgeS003G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08LogY ^ 2) 5 q11EdgeS003G005082P08LogP5 q11EdgeS003G005082P08LogP6 q11EdgeS003G005082P08LogP5_exact hBridge19
def q11EdgeS003G005082P08LogPositive : QI := ⟨((314543813771 : Rat) / 1099511627776), ((39317976727 : Rat) / 137438953472)⟩
theorem q11EdgeS003G005082P08LogPositive_exact : logPos q11EdgeS003G005082P08LogArgument q11EdgeS003G005082P08LogK = q11EdgeS003G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P08LogArgument q11EdgeS003G005082P08LogK q11EdgeS003G005082P08LogDown q11EdgeS003G005082P08LogUp q11EdgeS003G005082P08LogY q11EdgeS003G005082P08LogH0 q11EdgeS003G005082P08LogP6 q11EdgeS003G005082P08LogPositive
    q11EdgeS003G005082P08LogDown_exact q11EdgeS003G005082P08LogUp_exact q11EdgeS003G005082P08LogY_exact q11EdgeS003G005082P08LogH0_exact q11EdgeS003G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08LogDown = N3.frac (1463662766995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P08LogUp = N3.frac (365915691749) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P08LogY = N3.frac (364151139219) (2563174394771) := rfl
  have hBridge7 : q11EdgeS003G005082P08LogH0 = N3.frac (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156) (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055) := rfl
  have hBridge8 : q11EdgeS003G005082P08LogP6 = N3.frac (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761) (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1463662766995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463662766994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2563174394771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2563174394770 rfl
  have hInt15 : (0 : Int) * 2563174394771 ≤ (364151139219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364151139219 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G005082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364151139219 : Int) * (677785163853296214358053769312651329430480892960207412417057825677505968137363568017331154871282934180533970842018696062319156 : Int) * (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) = (246816239562914396246745304862859004201444479634471926466199773568662908799892458772697733182358601789914439695850836844790430076566579164 : Int) * 2563174394771 * 673200220000057734549589200323104420495511834990121178722399736039715032677712214051707659071985925912154062429357805500851055 := rfl
  have hBridge21 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0) = N3.frac (246816239562914396246745304862859004201444479634471926466199773568662908799892458772697733182358601789914439695850836844790430076566579164) (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (246816239562914396246745304862859004201444479634471926466199773568662908799892458772697733182358601789914439695850836844790430076566579164 : Int) * (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) = (493632479125828792493490609725718008402888959268943852932399547137325817599784917545395466364717203579828879391701673689580860153133158328 : Int) * 1 * 1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) = N3.frac (493632479125828792493490609725718008402888959268943852932399547137325817599784917545395466364717203579828879391701673689580860153133158328) (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (206118051202469535318453931866847252409312387521008550511498776928238783849467286262315036932912443885109561464137910995948810496077302609317380008924477660946211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364151139219 : Int) * (5437259683428546010693462643465420955829899451189549268570035786814139024422685233819593695042784803706101643569117774835324337280302323761 : Int) * (206118051202469535318453931866847252409312387521008550511498776928238783849467286262315036932912443885109561464137910995948810496077302609317380008924477660946211 : Int) = (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 2563174394771 * 80415149130297318091495689160783679421521316386486816463381633421144244031397371284018711866444315390613641678715519058692322946881593113040310638641 := rfl
  have hBridge31 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) = N3.frac (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659) (206118051202469535318453931866847252409312387521008550511498776928238783849467286262315036932912443885109561464137910995948810496077302609317380008924477660946211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2563174394771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (364151139219 : Int) * (364151139219 : Int) * (6569862978009682152142441 : Int) = (132606052194495519929961 : Int) * 2563174394771 * 2563174394771 := rfl
  have hBridge36 : (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) = N3.frac (132606052194495519929961) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G005082P08LogY ^ 2) = (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogY) := pow_two q11EdgeS003G005082P08LogY
  have hBridge38 : (q11EdgeS003G005082P08LogY ^ 2) = N3.frac (132606052194495519929961) (6569862978009682152142441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6569862978009682152142441 - (132606052194495519929961 : Int) * 1) * (6569862978009682152142441 : Int) = (6437256925815186632212480 : Int) * 1 * 6569862978009682152142441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2)) = N3.frac (6437256925815186632212480) (6569862978009682152142441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (206118051202469535318453931866847252409312387521008550511498776928238783849467286262315036932912443885109561464137910995948810496077302609317380008924477660946211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6569862978009682152142441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (201957766406961872486633547319820926175015975914189748532209541131490257055058658206485275787720060746125356789406049750210281489031797011164741504319998740398080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6437256925815186632212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 6569862978009682152142441 * (201957766406961872486633547319820926175015975914189748532209541131490257055058658206485275787720060746125356789406049750210281489031797011164741504319998740398080 : Int) = (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 206118051202469535318453931866847252409312387521008550511498776928238783849467286262315036932912443885109561464137910995948810496077302609317380008924477660946211 * (6437256925815186632212480 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))) = N3.frac (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659) (201957766406961872486633547319820926175015975914189748532209541131490257055058658206485275787720060746125356789406049750210281489031797011164741504319998740398080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (201957766406961872486633547319820926175015975914189748532209541131490257055058658206485275787720060746125356789406049750210281489031797011164741504319998740398080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) = (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 1 * 201957766406961872486633547319820926175015975914189748532209541131490257055058658206485275787720060746125356789406049750210281489031797011164741504319998740398080 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2)))) = N3.frac (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659) (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G005082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G005082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((365915691749 : Int) * 1099511627776 - (1463662766995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463662766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1463662766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1463662766995 : Int) = (1 : Int) * 1099511627776 * (1463662766995 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) / q11EdgeS003G005082P08LogDown) = N3.frac (1) (1463662766995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((493632479125828792493490609725718008402888959268943852932399547137325817599784917545395466364717203579828879391701673689580860153133158328 : Int) * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 - (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405) * (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) = (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529 : Int) * 1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) = N3.frac (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529) (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G005082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529 : Int) * 1 + (0 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) * (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) = (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogK : Rat) * L2.lo)) = N3.frac (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529) (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((493632479125828792493490609725718008402888959268943852932399547137325817599784917545395466364717203579828879391701673689580860153133158328 : Int) * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 + (1979984307950044325578782177813752267098853764732897250856906722855967744360166091682454430773539759215838206767102522873065687543978283326301122682659 : Int) * 1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405) * (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) = (28887628138889638299335427521991529396756084402246772554979732790958232592908517467007483803516193803726784974589434072554759148192467418448498157419599347932963 : Int) * 1725529566458352033339200674824851050651418235572671473035736066444326735303005491752900180740862733170915535080278143056848637425041833405 * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) = N3.frac (28887628138889638299335427521991529396756084402246772554979732790958232592908517467007483803516193803726784974589434072554759148192467418448498157419599347932963) (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463662766995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((28887628138889638299335427521991529396756084402246772554979732790958232592908517467007483803516193803726784974589434072554759148192467418448498157419599347932963 : Int) * 1463662766995 + (1 : Int) * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040) * (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) = (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191 : Int) * 100978883203480936243316773659910463087507987957094874266104770565745128527529329103242637893860030373062678394703024875105140744515898505582370752159999370199040 * 1463662766995 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) / q11EdgeS003G005082P08LogDown)) = N3.frac (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191) (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G005082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191 : Int) * 1 + (0 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) * (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Int) = (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) / q11EdgeS003G005082P08LogDown)) + ((q11EdgeS003G005082P08LogK : Rat) * L2.hi)) = N3.frac (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191) (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (314543813771 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 ≤ (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13005713649086493613876784613616279676497982060276401795425198048818171563801928061191578429795043943662247430873737326898507526761994389015479737652571627585536 rfl
  have hInt114 : (5777525626985933936687067774166793008225715973609813005102787657848883829439316395657430324030256988435941091231551531804110820489267208672108318153399420513529 : Int) * 1099511627776 < ((314543813771 : Int)+1) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7190062991609693634786570118365812941003615531142573057795756064330854141703937759456949148976962130950288248066867648122520622141185312100994412779428246454271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogK : Rat) * L2.lo))) = N3.frac (314543813771) 1099511627776 := root129_rdn_cert (314543813771 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((314543813816 : Int)-1) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 < (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10369029187035303040868455493380996249263085883079341418822189741090746691498749824757588896204820111400901269116693860670750275771958844272755078829988900765695 rfl
  have hInt118 : (5777525627791725767666301782329122053567416077848616217827637306110616713888136315083048785814673659809322308295249212256379630743273630873990943334334611133191 : Int) * 1099511627776 ≤ (314543813816 : Int) * 20195776640696187248663354731982092617501597591418974853220954113149025705505865820648527578772006074612535678940604975021028148903179701116474150431999874039808 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9826747453660884207794899238601096368238511708339633434398764372058279014007115995890938682567185963211634409823911114350277873131220856843719071602010973274112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) / q11EdgeS003G005082P08LogDown)) + ((q11EdgeS003G005082P08LogK : Rat) * L2.hi))) = N3.frac (314543813816) 1099511627776 := root129_rup_cert (314543813816 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G005082P08LogPositive.lo = N3.frac (314543813771) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G005082P08LogPositive.hi = N3.frac (39317976727) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (314543813771 : Int) * 1099511627776 = (314543813771 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogK : Rat) * L2.lo))) = q11EdgeS003G005082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (314543813816 : Int) * 137438953472 = (39317976727 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G005082P08LogY * q11EdgeS003G005082P08LogP6) / ((1 : Rat) - (q11EdgeS003G005082P08LogY ^ 2))))) + ((q11EdgeS003G005082P08LogUp - q11EdgeS003G005082P08LogDown) / q11EdgeS003G005082P08LogDown)) + ((q11EdgeS003G005082P08LogK : Rat) * L2.hi))) = q11EdgeS003G005082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G005082P08LogValue : QI := ⟨((314543813771 : Rat) / 1099511627776), ((39317976727 : Rat) / 137438953472)⟩
theorem q11EdgeS003G005082P08LogValue_exact : logI q11EdgeS003G005082P08LogArgument = q11EdgeS003G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P08LogArgument q11EdgeS003G005082P08LogK q11EdgeS003G005082P08LogPositive q11EdgeS003G005082P08LogValue q11EdgeS003G005082P08LogK_exact q11EdgeS003G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08LogArgument = N3.frac (3390326687230498459053382053253359459121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (3390326687230498459053382053253359459121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3390326687230498459053382053253359459120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P08LogPositive.lo = N3.frac (314543813771) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G005082P08LogPositive.hi = N3.frac (39317976727) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G005082P08LogValue.lo = N3.frac (314543813771) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G005082P08LogValue.hi = N3.frac (39317976727) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (314543813771 : Int) * 1099511627776 = (314543813771 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G005082P08LogPositive.lo = q11EdgeS003G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39317976727 : Int) * 137438953472 = (39317976727 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G005082P08LogPositive.hi = q11EdgeS003G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P08AtanMagnitude : Rat := ((8166756668712994177 : Rat) / 1579375215000000000)
def q11EdgeS003G005082P08AtanReduced : Rat := ((1579375215000000000 : Rat) / 8166756668712994177)
def q11EdgeS003G005082P08AtanRatio : Rat := ((-1849255808712994177 : Rat) / 34246401889851976708)
def q11EdgeS003G005082P08AtanDown : Rat := ((-29686013015 : Rat) / 549755813888)
def q11EdgeS003G005082P08AtanUp : Rat := ((-59372026029 : Rat) / 1099511627776)
def q11EdgeS003G005082P08AtanIndex : Nat := 1
theorem q11EdgeS003G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P08AtanArgument = q11EdgeS003G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P08AtanArgument = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1579375215000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1579375214999999999 rfl
  have hInt5 : (0 : Int) * 1579375215000000000 ≤ (8166756668712994177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8166756668712994177 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P08AtanMagnitude = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hInt8 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8166756668712994177 : Int) * 1579375215000000000 = (8166756668712994177 : Int) * 1579375215000000000 := rfl
  have hBridge11 : q11EdgeS003G005082P08AtanArgument = q11EdgeS003G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P08AtanMagnitude = q11EdgeS003G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P08AtanMagnitude = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1579375215000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1579375214999999999 rfl
  have hInt5 : (1 : Int) * 1579375215000000000 < (8166756668712994177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6587381453712994176 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1579375215000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1579375215000000000 * (8166756668712994177 : Int) = (1579375215000000000 : Int) * 1 * (8166756668712994177 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P08AtanMagnitude) = N3.frac (1579375215000000000) (8166756668712994177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P08AtanReduced = N3.frac (1579375215000000000) (8166756668712994177) := rfl
  have hInt14 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1579375215000000000 : Int) * 8166756668712994177 = (1579375215000000000 : Int) * 8166756668712994177 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P08AtanMagnitude) = q11EdgeS003G005082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P08AtanIndex_exact : atIdx q11EdgeS003G005082P08AtanReduced = q11EdgeS003G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P08AtanReduced = N3.frac (1579375215000000000) (8166756668712994177) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8166756668712994177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8166756668712994176 rfl
  have hInt12 : (1 : Int) * 8166756668712994177 ≤ (1579375215000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468245051287005823 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8166756668712994177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8166756668712994176 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1579375215000000000 : Int) * 8 < (3 : Int) * 8166756668712994177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11865268286138982530 rfl
  have hBridge25 : q11EdgeS003G005082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G005082P08AtanIndex]
theorem q11EdgeS003G005082P08AtanRatio_exact : (q11EdgeS003G005082P08AtanReduced - (q11EdgeS003G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P08AtanReduced * ((q11EdgeS003G005082P08AtanIndex : Rat) / 4)) = q11EdgeS003G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P08AtanReduced = N3.frac (1579375215000000000) (8166756668712994177) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G005082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G005082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32667026674851976708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1579375215000000000 : Int) * 4 - (1 : Int) * 8166756668712994177) * (32667026674851976708 : Int) = (-1849255808712994177 : Int) * 8166756668712994177 * 4 := rfl
  have hBridge16 : (q11EdgeS003G005082P08AtanReduced - ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1849255808712994177) (32667026674851976708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1579375215000000000 : Int) * (1 : Int) * (8166756668712994177 : Int) = (394843803750000000 : Int) * 8166756668712994177 * 4 := rfl
  have hBridge22 : (q11EdgeS003G005082P08AtanReduced * ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (394843803750000000) (8166756668712994177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8166756668712994177 + (394843803750000000 : Int) * 1) * (8166756668712994177 : Int) = (8561600472462994177 : Int) * 1 * 8166756668712994177 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P08AtanReduced * ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8561600472462994177) (8166756668712994177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32667026674851976708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8166756668712994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34246401889851976708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8561600472462994177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1849255808712994177 : Int) * 8166756668712994177 * (34246401889851976708 : Int) = (-1849255808712994177 : Int) * 32667026674851976708 * (8561600472462994177 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P08AtanReduced - ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P08AtanReduced * ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1849255808712994177) (34246401889851976708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P08AtanRatio = N3.frac (-1849255808712994177) (34246401889851976708) := rfl
  have hInt35 : (34246401889851976708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34246401889851976708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1849255808712994177 : Int) * 34246401889851976708 = (-1849255808712994177 : Int) * 34246401889851976708 := rfl
  have hBridge38 : ((q11EdgeS003G005082P08AtanReduced - ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P08AtanReduced * ((q11EdgeS003G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P08AtanDown_exact : rdn q11EdgeS003G005082P08AtanRatio = q11EdgeS003G005082P08AtanDown := by
  have hBridge1 : q11EdgeS003G005082P08AtanRatio = N3.frac (-1849255808712994177) (34246401889851976708) := rfl
  have hInt2 : 0 < (34246401889851976708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59372026030 : Int) * 34246401889851976708 ≤ (-1849255808712994177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25885242798250248888 rfl
  have hInt4 : (-1849255808712994177 : Int) * 1099511627776 < ((-59372026030 : Int)+1) * 34246401889851976708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8361159091601727819 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P08AtanRatio) = N3.frac (-59372026030) 1099511627776 := root129_rdn_cert (-59372026030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59372026030 : Int) * 549755813888 = (-29686013015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P08AtanRatio) = q11EdgeS003G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P08AtanUp_exact : rup q11EdgeS003G005082P08AtanRatio = q11EdgeS003G005082P08AtanUp := by
  have hBridge1 : q11EdgeS003G005082P08AtanRatio = N3.frac (-1849255808712994177) (34246401889851976708) := rfl
  have hInt2 : 0 < (34246401889851976708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59372026029 : Int)-1) * 34246401889851976708 < (-1849255808712994177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25885242798250248887 rfl
  have hInt4 : (-1849255808712994177 : Int) * 1099511627776 ≤ (-59372026029 : Int) * 34246401889851976708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8361159091601727820 rfl
  have hBridge5 : (rup q11EdgeS003G005082P08AtanRatio) = N3.frac (-59372026029) 1099511627776 := root129_rup_cert (-59372026029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P08AtanUp = N3.frac (-59372026029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59372026029 : Int) * 1099511627776 = (-59372026029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P08AtanRatio) = q11EdgeS003G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P08AtanH0 : Rat := ((1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G005082P08AtanH1 : Rat := ((1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G005082P08AtanH2 : Rat := ((19091884699611064126970100087904263688739739504105215585018414354964579637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G005082P08AtanH3 : Rat := ((9022581796734537000435747769850422560178917854239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G005082P08AtanH4 : Rat := ((3316614669621689485929959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P08AtanP1 : Rat := ((881259368726749390225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G005082P08AtanP2 : Rat := ((776618074968668841176302431792409325550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G005082P08AtanP3 : Rat := ((684401954488672435197514073923076913457368170632520231117640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G005082P08AtanP4 : Rat := ((603135634368040936494623101906115222028282689405848353662453741358346394459437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G005082P08AtanP5 : Rat := ((531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G005082P08AtanP6 : Rat := ((468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G005082P08AtanH6_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 6 0 = q11EdgeS003G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P08AtanH5_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 5 1 = q11EdgeS003G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-881259368726749390225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH6)) = q11EdgeS003G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 5 0 q11EdgeS003G005082P08AtanH6 q11EdgeS003G005082P08AtanH5 q11EdgeS003G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0504085ce2b834fb : q11EdgeS003G005082P08AtanH4 = N3.frac (3316614669621689485929959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanH4_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 4 2 = q11EdgeS003G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH4 = N3.frac (3316614669621689485929959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0504085ce2b834fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-881259368726749390225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-881259368726749390225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH5) = N3.frac (-881259368726749390225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-881259368726749390225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316614669621689485929959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH5)) = N3.frac (3316614669621689485929959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316614669621689485929959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316614669621689485929959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH5)) = q11EdgeS003G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 4 1 q11EdgeS003G005082P08AtanH5 q11EdgeS003G005082P08AtanH4 q11EdgeS003G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0da9930af69e796 : q11EdgeS003G005082P08AtanH3 = N3.frac (9022581796734537000435747769850422560178917854239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanH3_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 3 3 = q11EdgeS003G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH3 = N3.frac (9022581796734537000435747769850422560178917854239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0da9930af69e796
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH4 = N3.frac (3316614669621689485929959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0504085ce2b834fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-881259368726749390225 : Int) * (3316614669621689485929959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2922797750060686564221733225939803420309250775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH4) = N3.frac (-2922797750060686564221733225939803420309250775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2922797750060686564221733225939803420309250775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9022581796734537000435747769850422560178917854239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH4)) = N3.frac (9022581796734537000435747769850422560178917854239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9022581796734537000435747769850422560178917854239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9022581796734537000435747769850422560178917854239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH4)) = q11EdgeS003G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 3 2 q11EdgeS003G005082P08AtanH4 q11EdgeS003G005082P08AtanH3 q11EdgeS003G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86f66bd3b5e9f5cc : q11EdgeS003G005082P08AtanH2 = N3.frac (19091884699611064126970100087904263688739739504105215585018414354964579637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanH2_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 2 4 = q11EdgeS003G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH2 = N3.frac (19091884699611064126970100087904263688739739504105215585018414354964579637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86f66bd3b5e9f5cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH3 = N3.frac (9022581796734537000435747769850422560178917854239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c0da9930af69e796
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-881259368726749390225 : Int) * (9022581796734537000435747769850422560178917854239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-7951234738475738359808632465530173090946913350219189178420558681413775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH3) = N3.frac (-7951234738475738359808632465530173090946913350219189178420558681413775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-7951234738475738359808632465530173090946913350219189178420558681413775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19091884699611064126970100087904263688739739504105215585018414354964579637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH3)) = N3.frac (19091884699611064126970100087904263688739739504105215585018414354964579637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19091884699611064126970100087904263688739739504105215585018414354964579637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19091884699611064126970100087904263688739739504105215585018414354964579637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH3)) = q11EdgeS003G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 2 3 q11EdgeS003G005082P08AtanH3 q11EdgeS003G005082P08AtanH2 q11EdgeS003G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_07041e7932a4b714 : q11EdgeS003G005082P08AtanH1 = N3.frac (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanH1_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 1 5 = q11EdgeS003G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH1 = N3.frac (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07041e7932a4b714
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH2 = N3.frac (19091884699611064126970100087904263688739739504105215585018414354964579637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86f66bd3b5e9f5cc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-881259368726749390225 : Int) * (19091884699611064126970100087904263688739739504105215585018414354964579637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-3364980451636626356405898061460429615707154817168322115058177482694502478231036873732640369665 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH2) = N3.frac (-3364980451636626356405898061460429615707154817168322115058177482694502478231036873732640369665) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-3364980451636626356405898061460429615707154817168322115058177482694502478231036873732640369665 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH2)) = N3.frac (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH2)) = q11EdgeS003G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 1 4 q11EdgeS003G005082P08AtanH2 q11EdgeS003G005082P08AtanH1 q11EdgeS003G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bd7fc59b8c3a3eb : q11EdgeS003G005082P08AtanH0 = N3.frac (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanH0_exact : hsum (-q11EdgeS003G005082P08AtanDown ^ 2) 0 6 = q11EdgeS003G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge8 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (-881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P08AtanH0 = N3.frac (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8bd7fc59b8c3a3eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P08AtanH1 = N3.frac (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_07041e7932a4b714
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-881259368726749390225 : Int) * (1924029571492622080804726969614971361295327004028092575766842648325636578206643834436049555264511 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-1695569085585186269449949760966650867658512076775347383885172265827299255552250019382843598209238907735413807832804975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH1) = N3.frac (-1695569085585186269449949760966650867658512076775347383885172265827299255552250019382843598209238907735413807832804975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-1695569085585186269449949760966650867658512076775347383885172265827299255552250019382843598209238907735413807832804975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH1)) = N3.frac (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P08AtanDown ^ 2)) * q11EdgeS003G005082P08AtanH1)) = q11EdgeS003G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P08AtanDown ^ 2) 0 5 q11EdgeS003G005082P08AtanH1 q11EdgeS003G005082P08AtanH0 q11EdgeS003G005082P08AtanH1_exact hBridge33
theorem q11EdgeS003G005082P08AtanP0_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80a107ff7105b4e6 : q11EdgeS003G005082P08AtanP1 = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP1_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP1 = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_80a107ff7105b4e6
  have hBridge2 : q11EdgeS003G005082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP0 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (881259368726749390225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (881259368726749390225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP0 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 0 q11EdgeS003G005082P08AtanP0 q11EdgeS003G005082P08AtanP1 q11EdgeS003G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_89a06e7a03245384 : q11EdgeS003G005082P08AtanP2 = N3.frac (776618074968668841176302431792409325550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP2_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP2 = N3.frac (776618074968668841176302431792409325550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89a06e7a03245384
  have hBridge2 : q11EdgeS003G005082P08AtanP1 = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_80a107ff7105b4e6
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (881259368726749390225 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (776618074968668841176302431792409325550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP1 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (776618074968668841176302431792409325550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (776618074968668841176302431792409325550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (776618074968668841176302431792409325550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP1 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 1 q11EdgeS003G005082P08AtanP1 q11EdgeS003G005082P08AtanP2 q11EdgeS003G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ecf3dfc31b8c216d : q11EdgeS003G005082P08AtanP3 = N3.frac (684401954488672435197514073923076913457368170632520231117640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP3_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP3 = N3.frac (684401954488672435197514073923076913457368170632520231117640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ecf3dfc31b8c216d
  have hBridge2 : q11EdgeS003G005082P08AtanP2 = N3.frac (776618074968668841176302431792409325550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89a06e7a03245384
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (776618074968668841176302431792409325550625 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (684401954488672435197514073923076913457368170632520231117640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP2 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (684401954488672435197514073923076913457368170632520231117640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (684401954488672435197514073923076913457368170632520231117640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (684401954488672435197514073923076913457368170632520231117640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP2 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 2 q11EdgeS003G005082P08AtanP2 q11EdgeS003G005082P08AtanP3 q11EdgeS003G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4624ff42cfb799ad : q11EdgeS003G005082P08AtanP4 = N3.frac (603135634368040936494623101906115222028282689405848353662453741358346394459437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP4_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP4 = N3.frac (603135634368040936494623101906115222028282689405848353662453741358346394459437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4624ff42cfb799ad
  have hBridge2 : q11EdgeS003G005082P08AtanP3 = N3.frac (684401954488672435197514073923076913457368170632520231117640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ecf3dfc31b8c216d
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (684401954488672435197514073923076913457368170632520231117640625 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (603135634368040936494623101906115222028282689405848353662453741358346394459437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP3 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (603135634368040936494623101906115222028282689405848353662453741358346394459437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (603135634368040936494623101906115222028282689405848353662453741358346394459437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (603135634368040936494623101906115222028282689405848353662453741358346394459437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP3 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 3 q11EdgeS003G005082P08AtanP3 q11EdgeS003G005082P08AtanP4 q11EdgeS003G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c6e043661e8fa4a : q11EdgeS003G005082P08AtanP5 = N3.frac (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP5_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP5 = N3.frac (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c6e043661e8fa4a
  have hBridge2 : q11EdgeS003G005082P08AtanP4 = N3.frac (603135634368040936494623101906115222028282689405848353662453741358346394459437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4624ff42cfb799ad
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (603135634368040936494623101906115222028282689405848353662453741358346394459437890625 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP4 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP4 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 4 q11EdgeS003G005082P08AtanP4 q11EdgeS003G005082P08AtanP5 q11EdgeS003G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d5671adb979ac0e : q11EdgeS003G005082P08AtanP6 = N3.frac (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanP6_exact : (q11EdgeS003G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P08AtanP6 = N3.frac (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d5671adb979ac0e
  have hBridge2 : q11EdgeS003G005082P08AtanP5 = N3.frac (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6c6e043661e8fa4a
  have hBridge3 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-29686013015 : Int) * (-29686013015 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (881259368726749390225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P08AtanDown ^ 2) = (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanDown) := pow_two q11EdgeS003G005082P08AtanDown
  have hBridge10 : (q11EdgeS003G005082P08AtanDown ^ 2) = N3.frac (881259368726749390225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (531518928399787289593321994009287984201291353798783147882037828011700207115851042515164430507978994140625 : Int) * (881259368726749390225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P08AtanP5 * (q11EdgeS003G005082P08AtanDown ^ 2)) = N3.frac (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P08AtanP5 * (q11EdgeS003G005082P08AtanDown ^ 2)) = q11EdgeS003G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P08AtanDown ^ 2) 5 q11EdgeS003G005082P08AtanP5 q11EdgeS003G005082P08AtanP6 q11EdgeS003G005082P08AtanP5_exact hBridge19
def q11EdgeS003G005082P08AtanSeries : QI := ⟨((-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435 : Rat) / (9009 * 2 ^ 507)), ((-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G005082P08AtanShifted : QI := ⟨((343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G005082P08AtanPositive : QI := ⟨((2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G005082P08AtanValue : QI := ⟨((1517066357795 : Rat) / 1099511627776), ((1517066357797 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ffe84b338d85e8da : q11EdgeS003G005082P08AtanSeries.lo = N3.frac (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f69f1a1b1cdc5138 : q11EdgeS003G005082P08AtanSeries.hi = N3.frac (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanSeries_exact : atser q11EdgeS003G005082P08AtanRatio = q11EdgeS003G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P08AtanRatio q11EdgeS003G005082P08AtanDown q11EdgeS003G005082P08AtanUp q11EdgeS003G005082P08AtanH0 q11EdgeS003G005082P08AtanP6 q11EdgeS003G005082P08AtanSeries
    q11EdgeS003G005082P08AtanDown_exact q11EdgeS003G005082P08AtanUp_exact q11EdgeS003G005082P08AtanH0_exact q11EdgeS003G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08AtanDown = N3.frac (-29686013015) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G005082P08AtanUp = N3.frac (-59372026029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P08AtanH0 = N3.frac (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8bd7fc59b8c3a3eb
  have hBridge7 : q11EdgeS003G005082P08AtanP6 = N3.frac (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d5671adb979ac0e
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-29686013015 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29686013014 rfl
  have hBridge11 : q11EdgeS003G005082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-29686013015 : Int) * (1745862209736902755753550036760602908615238084046908143232957536799278952753892035018062693338446539593320150818255098257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-51827688280646354933089252523728986384398813390340179010523061614365736434067609043451044874531077774249014804252483746447405814855 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) = N3.frac (-51827688280646354933089252523728986384398813390340179010523061614365736434067609043451044874531077774249014804252483746447405814855) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G005082P08AtanDown) = N3.frac (29686013015) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-29686013015) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (29686013015 : Int) * (468406035307914855269034765192777162465555148737287961102405584935960612866270542196005887525367787520926011613808066650390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) = N3.frac (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat)) = N3.frac (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-51827688280646354933089252523728986384398813390340179010523061614365736434067609043451044874531077774249014804252483746447405814855 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) - (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat))) = N3.frac (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-51827688280646354933089252523728986384398813390340179010523061614365736434067609043451044874531077774249014804252483746447405814855 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13905107660455309926028407366000251828947239634615391229088825942217614695075483770141737458094694283007964165619547420295483548583984375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-203631449233588684089325150911552463994951188785962949247439295132478275507749445477043874070006477008881354233800740970063249240427091675090849523862222685 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) + (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat))) = N3.frac (-203631449233588684089325150911552463994951188785962949247439295132478275507749445477043874070006477008881354233800740970063249240427091675090849523862222685) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-59372026029 : Int) * 549755813888 - (-29686013015 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G005082P08AtanUp - q11EdgeS003G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-203631449233588684089325150911552463994951188785962949247439295132478275507749445477043874070006477008881354233800740970063249240427091675090849523862222685 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) + (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P08AtanUp - q11EdgeS003G005082P08AtanDown)) = N3.frac (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G005082P08AtanSeries.lo = N3.frac (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffe84b338d85e8da
  have hBridge53 : q11EdgeS003G005082P08AtanSeries.hi = N3.frac (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f69f1a1b1cdc5138
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) - (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat))) = q11EdgeS003G005082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G005082P08AtanDown * q11EdgeS003G005082P08AtanH0) + (((-q11EdgeS003G005082P08AtanDown) * q11EdgeS003G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P08AtanUp - q11EdgeS003G005082P08AtanDown)) = q11EdgeS003G005082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6cb7266721f38073 : q11EdgeS003G005082P08AtanShifted.lo = N3.frac (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aaab9050af301a8b : q11EdgeS003G005082P08AtanShifted.hi = N3.frac (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanShifted_exact : atanS q11EdgeS003G005082P08AtanReduced = q11EdgeS003G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P08AtanReduced q11EdgeS003G005082P08AtanRatio q11EdgeS003G005082P08AtanIndex q11EdgeS003G005082P08AtanSeries q11EdgeS003G005082P08AtanShifted
    q11EdgeS003G005082P08AtanIndex_exact q11EdgeS003G005082P08AtanRatio_exact q11EdgeS003G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082P08AtanSeries.lo = N3.frac (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ffe84b338d85e8da
  have hBridge9 : q11EdgeS003G005082P08AtanSeries.hi = N3.frac (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f69f1a1b1cdc5138
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-203631449233588703361804368302612021470323798062311984168313428709410519024862201390657841444626982425329471153047017219101582789119816204631047861264566435 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G005082P08AtanSeries.lo) = N3.frac (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-203631449230155599044183943146352658154716003819106367134735593338277818348415342206166521961649074948029425624403904932163743348622271019219913468890986333 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G005082P08AtanSeries.hi) = N3.frac (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082P08AtanShifted.lo = N3.frac (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cb7266721f38073
  have hBridge21 : q11EdgeS003G005082P08AtanShifted.hi = N3.frac (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaab9050af301a8b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G005082P08AtanSeries.lo) = q11EdgeS003G005082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G005082P08AtanSeries.hi) = q11EdgeS003G005082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_28b70ca59ee45426 : q11EdgeS003G005082P08AtanPositive.lo = N3.frac (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97cb0e9524c6fbd9 : q11EdgeS003G005082P08AtanPositive.hi = N3.frac (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P08AtanPositive_exact : atanP q11EdgeS003G005082P08AtanMagnitude = q11EdgeS003G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P08AtanMagnitude q11EdgeS003G005082P08AtanReduced q11EdgeS003G005082P08AtanShifted q11EdgeS003G005082P08AtanPositive
    q11EdgeS003G005082P08AtanReduced_exact q11EdgeS003G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08AtanMagnitude = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1579375215000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1579375214999999999 rfl
  have hInt7 : (1 : Int) * 1579375215000000000 < (8166756668712994177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6587381453712994176 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P08AtanShifted.lo = N3.frac (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6cb7266721f38073
  have hBridge24 : q11EdgeS003G005082P08AtanShifted.hi = N3.frac (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aaab9050af301a8b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (343844250226709554008895483103365280480034138976008556952891256341450874464201187927656267215811016558137531327156933156619649551222042490765054213804779847624445553036799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P08AtanShifted.hi) = N3.frac (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (343844250225072522298666630350292223832262926544216347199505862345932187610462721664888043814664512145521969424321700255908800741194122012220830338752145719273012849783297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P08AtanShifted.lo) = N3.frac (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P08AtanPositive.lo = N3.frac (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b70ca59ee45426
  have hBridge46 : q11EdgeS003G005082P08AtanPositive.hi = N3.frac (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97cb0e9524c6fbd9
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P08AtanShifted.hi) = q11EdgeS003G005082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P08AtanShifted.lo) = q11EdgeS003G005082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P08AtanValue_exact : atanI q11EdgeS003G005082P08AtanArgument = q11EdgeS003G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P08AtanArgument q11EdgeS003G005082P08AtanMagnitude q11EdgeS003G005082P08AtanPositive q11EdgeS003G005082P08AtanValue
    q11EdgeS003G005082P08AtanMagnitude_exact q11EdgeS003G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08AtanArgument = N3.frac (8166756668712994177) (1579375215000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1579375215000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1579375214999999999 rfl
  have hInt7 : (0 : Int) * 1579375215000000000 ≤ (8166756668712994177 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8166756668712994177 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P08AtanPositive.lo = N3.frac (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28b70ca59ee45426
  have hBridge10 : q11EdgeS003G005082P08AtanPositive.hi = N3.frac (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97cb0e9524c6fbd9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1517066357795 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 832356297041925670484876411492069488988164271326245564859584612733716384141699670048173837328458734443477060951661051507094615787419538656455658688656551962030907857043456 rfl
  have hInt13 : (2483471787183019075138195413852860117094359515068416071695519672207452586739986025525542701009272888652638448408909118407129033976577285561859917951553489701140803437703681 : Int) * 1099511627776 < ((1517066357795 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 967568995105067866316199392873155166915139451378952841418184670419241951540045512138311774351477212319971311686595093495471196237841783732303905828719448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P08AtanPositive.lo) = N3.frac (1517066357795) 1099511627776 := root129_rdn_cert (1517066357795 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1517066357797 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 832366415224781112914842175729139584225683906662700056296229310878306528630312509740613656787368373610334618224534464213096409143631810311691841368731942237953751030693887 rfl
  have hInt17 : (2483471787184656106857423893066668141426136106522034404728421584816497265625113338204075716088828118976186438370144031041657124649796486765416970886732430441436033963544063 : Int) * 1099511627776 ≤ (1517066357797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 967558876922212423886233628636085071677619816042498349981539972274651807051432672445871954892567573153113754413721680789469402881629512077067723148644057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G005082P08AtanPositive.hi) = N3.frac (1517066357797) 1099511627776 := root129_rup_cert (1517066357797 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P08AtanValue.lo = N3.frac (1517066357795) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082P08AtanValue.hi = N3.frac (1517066357797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1517066357795 : Int) * 1099511627776 = (1517066357795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P08AtanPositive.lo) = q11EdgeS003G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1517066357797 : Int) * 1099511627776 = (1517066357797 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P08AtanPositive.hi) = q11EdgeS003G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P08 : EV := ⟨⟨((-367505531797 : Rat) / 549755813888), ((-735011063567 : Rat) / 1099511627776)⟩, ⟨((314543813771 : Rat) / 2199023255552), ((39317976727 : Rat) / 274877906944)⟩, ⟨((1517066357795 : Rat) / 1099511627776), ((1517066357797 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082P08AtU_exact : edge q11EdgeS003G005082P08U q11EdgeS003G005082Y = q11EdgeS003G005082P08 := by
  refine q11Edge082_exact q11EdgeS003G005082P08U q11EdgeS003G005082Y q11EdgeS003G005082P08LogArgument q11EdgeS003G005082P08AtanArgument q11EdgeS003G005082P08LogValue q11EdgeS003G005082P08AtanValue q11EdgeS003G005082P08
    q11EdgeS003G005082P08LogArgument_exact q11EdgeS003G005082P08AtanArgument_exact q11EdgeS003G005082P08LogValue_exact q11EdgeS003G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P08U = N3.frac (57167296680990959239) (50466150063568805000) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (50466150063568805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50466150063568804999 rfl
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (57167296680990959239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57167296680990959239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P08LogValue.lo = N3.frac (314543813771) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G005082P08LogValue.hi = N3.frac (39317976727) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (314543813771 : Int) * (2199023255552 : Int) = (314543813771 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) = N3.frac (314543813771) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39317976727 : Int) * (274877906944 : Int) = (39317976727 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) = N3.frac (39317976727) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P08AtanValue.lo = N3.frac (1517066357795) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082P08AtanValue.hi = N3.frac (1517066357797) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((314543813771 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1884479441781 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1884479441781) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57167296680990959239 : Int) * (-1884479441781 : Int) * (110976237607964845322650255360000 : Int) = (-107730595337522656900618444564659 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-107730595337522656900618444564659) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1517066357795 : Int) * (173400371262445070816641024 : Int) = (52412871984631922988984375 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.lo) = N3.frac (52412871984631922988984375) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-107730595337522656900618444564659 : Int) * 173400371262445070816641024 + (52412871984631922988984375 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (-74186357267358226187668444564659 : Int) * 110976237607964845322650255360000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.lo)) = N3.frac (-74186357267358226187668444564659) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39317976727 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235559930217 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235559930217) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (57167296680990959239 : Int) * (-235559930217 : Int) * (13872029700995605665331281920000 : Int) = (-13466324416868766068746731424863 : Int) * 50466150063568805000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-13466324416868766068746731424863) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1517066357797 : Int) * (173400371262445070816641024 : Int) = (52412871984701020654640625 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.hi) = N3.frac (52412871984701020654640625) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13466324416868766068746731424863 : Int) * 173400371262445070816641024 + (52412871984701020654640625 : Int) * 13872029700995605665331281920000) * (13872029700995605665331281920000 : Int) = (-9273294658092684416375481424863 : Int) * 13872029700995605665331281920000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.hi)) = N3.frac (-9273294658092684416375481424863) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-735011063594 : Int) * 110976237607964845322650255360000 ≤ (-74186357267358226187668444564659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85772859455537949551062591471616 rfl
  have hInt80 : (-74186357267358226187668444564659 : Int) * 1099511627776 < ((-735011063594 : Int)+1) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25203378152426895771587663888383 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.lo))) = N3.frac (-735011063594) 1099511627776 := root129_rdn_cert (-735011063594 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13872029700995605665331281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-735011063567 : Int)-1) * 13872029700995605665331281920000 < (-9273294658092684416375481424863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9692334442997657613280122765311 rfl
  have hInt84 : (-9273294658092684416375481424863 : Int) * 1099511627776 ≤ (-735011063567 : Int) * 13872029700995605665331281920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4179695257997948052051159154688 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.hi))) = N3.frac (-735011063567) 1099511627776 := root129_rup_cert (-735011063567 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P08.g.lo = N3.frac (-367505531797) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-735011063594 : Int) * 549755813888 = (-367505531797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.lo))) = q11EdgeS003G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P08.g.hi = N3.frac (-735011063567) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-735011063567 : Int) * 1099511627776 = (-735011063567 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P08AtanValue.hi))) = q11EdgeS003G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P08.l.lo = N3.frac (314543813771) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (314543813771 : Int) * 2199023255552 = (314543813771 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.lo) = q11EdgeS003G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P08.l.hi = N3.frac (39317976727) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39317976727 : Int) * 274877906944 = (39317976727 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P08LogValue.hi) = q11EdgeS003G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P08.a.lo = N3.frac (1517066357795) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1517066357795 : Int) * 1099511627776 = (1517066357795 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082P08AtanValue.lo = q11EdgeS003G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P08.a.hi = N3.frac (1517066357797) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1517066357797 : Int) * 1099511627776 = (1517066357797 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082P08AtanValue.hi = q11EdgeS003G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P08_exact : edge (q11EdgeS003G005082X - pinnedEdge 8) q11EdgeS003G005082Y = q11EdgeS003G005082P08 := by
  rw [q11EdgeS003G005082P08U_exact]
  exact q11EdgeS003G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
