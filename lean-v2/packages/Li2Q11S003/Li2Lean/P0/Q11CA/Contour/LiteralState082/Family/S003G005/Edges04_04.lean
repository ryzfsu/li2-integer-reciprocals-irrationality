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
def q11EdgeS003G005082P04U : Rat := ((82400371712775361739 : Rat) / 50466150063568805000)
def q11EdgeS003G005082P04LogArgument : Rat := ((6912048135821608516979326640162305104121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082P04AtanArgument : Rat := ((82400371712775361739 : Rat) / 11055626505000000000)
theorem q11EdgeS003G005082P04U_exact : q11EdgeS003G005082X - pinnedEdge 4 = q11EdgeS003G005082P04U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (24 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (82400371712775361739 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 4) = N3.frac (82400371712775361739) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P04U = N3.frac (82400371712775361739) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82400371712775361739 : Int) * 50466150063568805000 = (82400371712775361739 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 4) = q11EdgeS003G005082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P04LogArgument_exact : q11EdgeS003G005082P04U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P04LogArgument := by
  have hBridge1 : q11EdgeS003G005082P04U = N3.frac (82400371712775361739) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82400371712775361739 : Int) * (82400371712775361739 : Int) * (2546832302238645700942492969128025000000 : Int) = (6789821258403550001954326640162305104121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082P04U * q11EdgeS003G005082P04U) = N3.frac (6789821258403550001954326640162305104121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04U ^ 2) = (q11EdgeS003G005082P04U * q11EdgeS003G005082P04U) := pow_two q11EdgeS003G005082P04U
  have hBridge8 : (q11EdgeS003G005082P04U ^ 2) = N3.frac (6789821258403550001954326640162305104121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6789821258403550001954326640162305104121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P04U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P04LogArgument = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 = (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P04U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P04AtanArgument_exact : q11EdgeS003G005082P04U / q11EdgeS003G005082Y = q11EdgeS003G005082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P04U = N3.frac (82400371712775361739) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (82400371712775361739 : Int) * 10093230012713761 * (11055626505000000000 : Int) = (82400371712775361739 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P04U / q11EdgeS003G005082Y) = N3.frac (82400371712775361739) (11055626505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P04AtanArgument = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hInt10 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (82400371712775361739 : Int) * 11055626505000000000 = (82400371712775361739 : Int) * 11055626505000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P04U / q11EdgeS003G005082Y) = q11EdgeS003G005082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P04LogK : Int := 2
def q11EdgeS003G005082P04LogDown : Rat := ((46625795763 : Rat) / 68719476736)
def q11EdgeS003G005082P04LogUp : Rat := ((746012732209 : Rat) / 1099511627776)
def q11EdgeS003G005082P04LogY : Rat := ((-22093680973 : Rat) / 115345272499)
theorem q11EdgeS003G005082P04LogK_exact : logRed q11EdgeS003G005082P04LogArgument = q11EdgeS003G005082P04LogK := by
  have hBridge1 : q11EdgeS003G005082P04LogArgument = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (740521234271811937057048274656682502281 : Int) * 6912048135821608516979326640162305104121 + (-2009758715713498932310518269316436340341 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P04LogArgument.num = (6912048135821608516979326640162305104121 : Int) ∧ q11EdgeS003G005082P04LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (740521234271811937057048274656682502281) (-2009758715713498932310518269316436340341) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6912048135821608516979326640162305104121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6912048135821608516979326640162305104121 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6912048135821608516979326640162305104121 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2546832302238645700942492969128025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2546832302238645700942492969128025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2546832302238645700942492969128025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6912048135821608516979326640162305104121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P04LogArgument / pow2z (2 : Int)) = N3.frac (6912048135821608516979326640162305104121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10187329208954582803769971876512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187329208954582803769971876512099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6912048135821608516979326640162305104121 : Int) * 3 ≤ (4 : Int) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20013172428353505664141907585561484687637 rfl
  have hBridge42 : (q11EdgeS003G005082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10187329208954582803769971876512100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187329208954582803769971876512099999999 rfl
  have hInt45 : (2 : Int) * 10187329208954582803769971876512100000000 ≤ (6912048135821608516979326640162305104121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361485989555659943398036167462715312363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6912048135821608516979326640162305104121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G005082P04LogDown_exact : rdn (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK) = q11EdgeS003G005082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogArgument = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6912048135821608516979326640162305104121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK) = N3.frac (6912048135821608516979326640162305104121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746012732208 : Int) * 10187329208954582803769971876512100000000 ≤ (6912048135821608516979326640162305104121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8711458835354926321144599496717075664896 rfl
  have hInt18 : (6912048135821608516979326640162305104121 : Int) * 1099511627776 < ((746012732208 : Int)+1) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475870373599656482625372379795024335103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK)) = N3.frac (746012732208) 1099511627776 := root129_rdn_cert (746012732208 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P04LogDown = N3.frac (46625795763) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746012732208 : Int) * 68719476736 = (46625795763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK)) = q11EdgeS003G005082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P04LogUp_exact : rup (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK) = q11EdgeS003G005082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogArgument = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10187329208954582803769971876512100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6912048135821608516979326640162305104121 : Int) * 1 * (10187329208954582803769971876512100000000 : Int) = (6912048135821608516979326640162305104121 : Int) * 2546832302238645700942492969128025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK) = N3.frac (6912048135821608516979326640162305104121) (10187329208954582803769971876512100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10187329208954582803769971876512100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746012732209 : Int)-1) * 10187329208954582803769971876512100000000 < (6912048135821608516979326640162305104121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8711458835354926321144599496717075664895 rfl
  have hInt18 : (6912048135821608516979326640162305104121 : Int) * 1099511627776 ≤ (746012732209 : Int) * 10187329208954582803769971876512100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1475870373599656482625372379795024335104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK)) = N3.frac (746012732209) 1099511627776 := root129_rup_cert (746012732209 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P04LogUp = N3.frac (746012732209) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746012732209 : Int) * 1099511627776 = (746012732209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P04LogArgument / pow2z q11EdgeS003G005082P04LogK)) = q11EdgeS003G005082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P04LogY_exact : logCoordinate q11EdgeS003G005082P04LogDown = q11EdgeS003G005082P04LogY := by
  have hBridge1 : q11EdgeS003G005082P04LogDown = N3.frac (46625795763) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46625795763 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22093680973 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P04LogDown - (1 : Rat)) = N3.frac (-22093680973) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((46625795763 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (115345272499 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P04LogDown + (1 : Rat)) = N3.frac (115345272499) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22093680973 : Int) * 68719476736 * (115345272499 : Int) = (-22093680973 : Int) * 68719476736 * (115345272499 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P04LogDown - (1 : Rat)) / (q11EdgeS003G005082P04LogDown + (1 : Rat))) = N3.frac (-22093680973) (115345272499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P04LogDown = ((q11EdgeS003G005082P04LogDown - (1 : Rat)) / (q11EdgeS003G005082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P04LogDown = N3.frac (-22093680973) (115345272499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt23 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22093680973 : Int) * 115345272499 = (-22093680973 : Int) * 115345272499 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P04LogDown = q11EdgeS003G005082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P04LogH0 : Rat := ((208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964 : Rat) / 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495)
def q11EdgeS003G005082P04LogH1 : Rat := ((5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061 : Rat) / 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495)
def q11EdgeS003G005082P04LogH2 : Rat := ((239438840156207864331406049082015434623822848474449472683959450558624 : Rat) / 1165746164464922572222126009464569779582184633758512373097527196925495)
def q11EdgeS003G005082P04LogH3 : Rat := ((18039122444314096195980780159113366540773298015 : Rat) / 122668324147430870197182453279550773720392130693)
def q11EdgeS003G005082P04LogH4 : Rat := ((150743027416984542795572 : Rat) / 1317148656898988004795099)
def q11EdgeS003G005082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P04LogP1 : Rat := ((488130738936702226729 : Rat) / 13304531887868565705001)
def q11EdgeS003G005082P04LogP2 : Rat := ((238271618294890943316351253563066922039441 : Rat) / 177010568755311501006035286117677884156410001)
def q11EdgeS003G005082P04LogP3 : Rat := ((116307701105928973213673385637606525286536081546246630662418489 : Rat) / 2355042756494793075196214160534484403196332593451540147671772115001)
def q11EdgeS003G005082P04LogP4 : Rat := ((56773364084866208482027266535607929178202878626636341302831310234115928942759592481 : Rat) / 31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001)
def q11EdgeS003G005082P04LogP5 : Rat := ((27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649 : Rat) / 416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001)
def q11EdgeS003G005082P04LogP6 : Rat := ((13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121 : Rat) / 5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001)
theorem q11EdgeS003G005082P04LogH6_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 6 0 = q11EdgeS003G005082P04LogH6 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P04LogH5_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 5 1 = q11EdgeS003G005082P04LogH5 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13304531887868565705001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH6)) = q11EdgeS003G005082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 5 0 q11EdgeS003G005082P04LogH6 q11EdgeS003G005082P04LogH5 q11EdgeS003G005082P04LogH6_exact hBridge32
theorem q11EdgeS003G005082P04LogH4_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 4 2 = q11EdgeS003G005082P04LogH4 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH4 = N3.frac (150743027416984542795572) (1317148656898988004795099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146349850766554222755011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (1 : Int) * (146349850766554222755011 : Int) = (488130738936702226729 : Int) * 13304531887868565705001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH5) = N3.frac (488130738936702226729) (146349850766554222755011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146349850766554222755011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1317148656898988004795099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146349850766554222755011 + (488130738936702226729 : Int) * 9) * (1317148656898988004795099 : Int) = (150743027416984542795572 : Int) * 9 * 146349850766554222755011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH5)) = N3.frac (150743027416984542795572) (1317148656898988004795099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1317148656898988004795099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1317148656898988004795099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150743027416984542795572 : Int) * 1317148656898988004795099 = (150743027416984542795572 : Int) * 1317148656898988004795099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH5)) = q11EdgeS003G005082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 4 1 q11EdgeS003G005082P04LogH5 q11EdgeS003G005082P04LogH4 q11EdgeS003G005082P04LogH5_exact hBridge32
theorem q11EdgeS003G005082P04LogH3_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 3 3 = q11EdgeS003G005082P04LogH3 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH3 = N3.frac (18039122444314096195980780159113366540773298015) (122668324147430870197182453279550773720392130693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH4 = N3.frac (150743027416984542795572) (1317148656898988004795099) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1317148656898988004795099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17524046306775838599597493325650110531484590099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (150743027416984542795572 : Int) * (17524046306775838599597493325650110531484590099 : Int) = (73582305362608228054755261923322287041243988 : Int) * 13304531887868565705001 * 1317148656898988004795099 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH4) = N3.frac (73582305362608228054755261923322287041243988) (17524046306775838599597493325650110531484590099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17524046306775838599597493325650110531484590099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122668324147430870197182453279550773720392130693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17524046306775838599597493325650110531484590099 + (73582305362608228054755261923322287041243988 : Int) * 7) * (122668324147430870197182453279550773720392130693 : Int) = (18039122444314096195980780159113366540773298015 : Int) * 7 * 17524046306775838599597493325650110531484590099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH4)) = N3.frac (18039122444314096195980780159113366540773298015) (122668324147430870197182453279550773720392130693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122668324147430870197182453279550773720392130693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122668324147430870197182453279550773720392130693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18039122444314096195980780159113366540773298015 : Int) * 122668324147430870197182453279550773720392130693 = (18039122444314096195980780159113366540773298015 : Int) * 122668324147430870197182453279550773720392130693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH4)) = q11EdgeS003G005082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 3 2 q11EdgeS003G005082P04LogH4 q11EdgeS003G005082P04LogH3 q11EdgeS003G005082P04LogH4_exact hBridge32
theorem q11EdgeS003G005082P04LogH2_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 2 4 = q11EdgeS003G005082P04LogH2 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH2 = N3.frac (239438840156207864331406049082015434623822848474449472683959450558624) (1165746164464922572222126009464569779582184633758512373097527196925495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH3 = N3.frac (18039122444314096195980780159113366540773298015) (122668324147430870197182453279550773720392130693) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122668324147430870197182453279550773720392130693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233149232892984514444425201892913955916436926751702474619505439385099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (18039122444314096195980780159113366540773298015 : Int) * (233149232892984514444425201892913955916436926751702474619505439385099 : Int) = (1257921452644669977396169437820295741477184344549399612890802234705 : Int) * 13304531887868565705001 * 122668324147430870197182453279550773720392130693 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH3) = N3.frac (1257921452644669977396169437820295741477184344549399612890802234705) (233149232892984514444425201892913955916436926751702474619505439385099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233149232892984514444425201892913955916436926751702474619505439385099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1165746164464922572222126009464569779582184633758512373097527196925495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233149232892984514444425201892913955916436926751702474619505439385099 + (1257921452644669977396169437820295741477184344549399612890802234705 : Int) * 5) * (1165746164464922572222126009464569779582184633758512373097527196925495 : Int) = (239438840156207864331406049082015434623822848474449472683959450558624 : Int) * 5 * 233149232892984514444425201892913955916436926751702474619505439385099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH3)) = N3.frac (239438840156207864331406049082015434623822848474449472683959450558624) (1165746164464922572222126009464569779582184633758512373097527196925495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1165746164464922572222126009464569779582184633758512373097527196925495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1165746164464922572222126009464569779582184633758512373097527196925495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239438840156207864331406049082015434623822848474449472683959450558624 : Int) * 1165746164464922572222126009464569779582184633758512373097527196925495 = (239438840156207864331406049082015434623822848474449472683959450558624 : Int) * 1165746164464922572222126009464569779582184633758512373097527196925495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH3)) = q11EdgeS003G005082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 2 3 q11EdgeS003G005082P04LogH3 q11EdgeS003G005082P04LogH2 q11EdgeS003G005082P04LogH3_exact hBridge32
theorem q11EdgeS003G005082P04LogH1_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 1 5 = q11EdgeS003G005082P04LogH1 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH1 = N3.frac (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061) (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH2 = N3.frac (239438840156207864331406049082015434623822848474449472683959450558624) (1165746164464922572222126009464569779582184633758512373097527196925495) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1165746164464922572222126009464569779582184633758512373097527196925495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (239438840156207864331406049082015434623822848474449472683959450558624 : Int) * (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) = (116877457975596674837222120027877997612901523366376781881376349088720322803118483754260896 : Int) * 13304531887868565705001 * 1165746164464922572222126009464569779582184633758512373097527196925495 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH2) = N3.frac (116877457975596674837222120027877997612901523366376781881376349088720322803118483754260896) (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 + (116877457975596674837222120027877997612901523366376781881376349088720322803118483754260896 : Int) * 3) * (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) = (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061 : Int) * 3 * 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH2)) = N3.frac (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061) (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061 : Int) * 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 = (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061 : Int) * 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH2)) = q11EdgeS003G005082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 1 4 q11EdgeS003G005082P04LogH2 q11EdgeS003G005082P04LogH1 q11EdgeS003G005082P04LogH2_exact hBridge32
theorem q11EdgeS003G005082P04LogH0_exact : hsum (q11EdgeS003G005082P04LogY ^ 2) 0 6 = q11EdgeS003G005082P04LogH0 := by
  have hBridge1 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt2 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge6 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge8 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P04LogH0 = N3.frac (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964) (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P04LogH1 = N3.frac (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061) (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495) := rfl
  have hInt19 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (488130738936702226729 : Int) * (5286779797403608606272563155938018546202698138731544747614810627778524271698594791869561061 : Int) * (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) = (2580639729102252361296829356695132220081035770986422035470902976112471779914945657263891977126493168754531799469 : Int) * 13304531887868565705001 * 15509707018284035794306023107730421645769389846095503897200302836069411846686428924345900495 := rfl
  have hBridge23 : ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH1) = N3.frac (2580639729102252361296829356695132220081035770986422035470902976112471779914945657263891977126493168754531799469) (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 + (2580639729102252361296829356695132220081035770986422035470902976112471779914945657263891977126493168754531799469 : Int) * 1) * (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) = (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964 : Int) * 1 * 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH1)) = N3.frac (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964) (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964 : Int) * 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 = (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964 : Int) * 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P04LogY ^ 2) * q11EdgeS003G005082P04LogH1)) = q11EdgeS003G005082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 0 5 q11EdgeS003G005082P04LogH1 q11EdgeS003G005082P04LogH0 q11EdgeS003G005082P04LogH1_exact hBridge32
theorem q11EdgeS003G005082P04LogP0_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P04LogP0 := by
  have hBridge1 : q11EdgeS003G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P04LogP1_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P04LogP1 := by
  have hBridge1 : q11EdgeS003G005082P04LogP1 = N3.frac (488130738936702226729) (13304531887868565705001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (488130738936702226729 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 1 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP0 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (488130738936702226729 : Int) * 13304531887868565705001 = (488130738936702226729 : Int) * 13304531887868565705001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP0 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 0 q11EdgeS003G005082P04LogP0 q11EdgeS003G005082P04LogP1 q11EdgeS003G005082P04LogP0_exact hBridge19
theorem q11EdgeS003G005082P04LogP2_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P04LogP2 := by
  have hBridge1 : q11EdgeS003G005082P04LogP2 = N3.frac (238271618294890943316351253563066922039441) (177010568755311501006035286117677884156410001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP1 = N3.frac (488130738936702226729) (13304531887868565705001) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177010568755311501006035286117677884156410001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (488130738936702226729 : Int) * (488130738936702226729 : Int) * (177010568755311501006035286117677884156410001 : Int) = (238271618294890943316351253563066922039441 : Int) * 13304531887868565705001 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP1 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (238271618294890943316351253563066922039441) (177010568755311501006035286117677884156410001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177010568755311501006035286117677884156410001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177010568755311501006035286117677884156410001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238271618294890943316351253563066922039441 : Int) * 177010568755311501006035286117677884156410001 = (238271618294890943316351253563066922039441 : Int) * 177010568755311501006035286117677884156410001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP1 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 1 q11EdgeS003G005082P04LogP1 q11EdgeS003G005082P04LogP2 q11EdgeS003G005082P04LogP1_exact hBridge19
theorem q11EdgeS003G005082P04LogP3_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P04LogP3 := by
  have hBridge1 : q11EdgeS003G005082P04LogP3 = N3.frac (116307701105928973213673385637606525286536081546246630662418489) (2355042756494793075196214160534484403196332593451540147671772115001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP2 = N3.frac (238271618294890943316351253563066922039441) (177010568755311501006035286117677884156410001) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (177010568755311501006035286117677884156410001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2355042756494793075196214160534484403196332593451540147671772115001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238271618294890943316351253563066922039441 : Int) * (488130738936702226729 : Int) * (2355042756494793075196214160534484403196332593451540147671772115001 : Int) = (116307701105928973213673385637606525286536081546246630662418489 : Int) * 177010568755311501006035286117677884156410001 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP2 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (116307701105928973213673385637606525286536081546246630662418489) (2355042756494793075196214160534484403196332593451540147671772115001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2355042756494793075196214160534484403196332593451540147671772115001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2355042756494793075196214160534484403196332593451540147671772115001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116307701105928973213673385637606525286536081546246630662418489 : Int) * 2355042756494793075196214160534484403196332593451540147671772115001 = (116307701105928973213673385637606525286536081546246630662418489 : Int) * 2355042756494793075196214160534484403196332593451540147671772115001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP2 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 2 q11EdgeS003G005082P04LogP2 q11EdgeS003G005082P04LogP3 q11EdgeS003G005082P04LogP2_exact hBridge19
theorem q11EdgeS003G005082P04LogP4_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P04LogP4 := by
  have hBridge1 : q11EdgeS003G005082P04LogP4 = N3.frac (56773364084866208482027266535607929178202878626636341302831310234115928942759592481) (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP3 = N3.frac (116307701105928973213673385637606525286536081546246630662418489) (2355042756494793075196214160534484403196332593451540147671772115001) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (2355042756494793075196214160534484403196332593451540147671772115001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116307701105928973213673385637606525286536081546246630662418489 : Int) * (488130738936702226729 : Int) * (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 : Int) = (56773364084866208482027266535607929178202878626636341302831310234115928942759592481 : Int) * 2355042756494793075196214160534484403196332593451540147671772115001 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP3 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (56773364084866208482027266535607929178202878626636341302831310234115928942759592481) (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56773364084866208482027266535607929178202878626636341302831310234115928942759592481 : Int) * 31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 = (56773364084866208482027266535607929178202878626636341302831310234115928942759592481 : Int) * 31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP3 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 3 q11EdgeS003G005082P04LogP3 q11EdgeS003G005082P04LogP4 q11EdgeS003G005082P04LogP3_exact hBridge19
theorem q11EdgeS003G005082P04LogP5_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P04LogP5 := by
  have hBridge1 : q11EdgeS003G005082P04LogP5 = N3.frac (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649) (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP4 = N3.frac (56773364084866208482027266535607929178202878626636341302831310234115928942759592481) (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56773364084866208482027266535607929178202878626636341302831310234115928942759592481 : Int) * (488130738936702226729 : Int) * (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 : Int) = (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649 : Int) * 31332741451078860190517218399455397264180585547667684640808692598120023932699856412820001 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP4 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649) (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649 : Int) * 416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 = (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649 : Int) * 416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP4 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 4 q11EdgeS003G005082P04LogP4 q11EdgeS003G005082P04LogP5 q11EdgeS003G005082P04LogP4_exact hBridge19
theorem q11EdgeS003G005082P04LogP6_exact : (q11EdgeS003G005082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P04LogP6 := by
  have hBridge1 : q11EdgeS003G005082P04LogP6 = N3.frac (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121) (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001) := rfl
  have hBridge2 : q11EdgeS003G005082P04LogP5 = N3.frac (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649) (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001) := rfl
  have hBridge3 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hInt4 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge8 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge10 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge9.trans hBridge8
  have hInt11 : (416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27712824162668173534784242165311489288405037486675591197858911263761682380941796577741030037077305624649 : Int) * (488130738936702226729 : Int) * (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 : Int) = (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121 : Int) * 416867457770219890624421593171521537309495629304493605713886366339778076207063590599005582258404362063078525001 * 13304531887868565705001 := rfl
  have hBridge15 : (q11EdgeS003G005082P04LogP5 * (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121) (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121 : Int) * 5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 = (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121 : Int) * 5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 := rfl
  have hBridge19 : (q11EdgeS003G005082P04LogP5 * (q11EdgeS003G005082P04LogY ^ 2)) = q11EdgeS003G005082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04LogY ^ 2) 5 q11EdgeS003G005082P04LogP5 q11EdgeS003G005082P04LogP6 q11EdgeS003G005082P04LogP5_exact hBridge19
def q11EdgeS003G005082P04LogPositive : QI := ⟨((1097769607879 : Rat) / 1099511627776), ((1097769610015 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P04LogPositive_exact : logPos q11EdgeS003G005082P04LogArgument q11EdgeS003G005082P04LogK = q11EdgeS003G005082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P04LogArgument q11EdgeS003G005082P04LogK q11EdgeS003G005082P04LogDown q11EdgeS003G005082P04LogUp q11EdgeS003G005082P04LogY q11EdgeS003G005082P04LogH0 q11EdgeS003G005082P04LogP6 q11EdgeS003G005082P04LogPositive
    q11EdgeS003G005082P04LogDown_exact q11EdgeS003G005082P04LogUp_exact q11EdgeS003G005082P04LogY_exact q11EdgeS003G005082P04LogH0_exact q11EdgeS003G005082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04LogDown = N3.frac (46625795763) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G005082P04LogUp = N3.frac (746012732209) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P04LogY = N3.frac (-22093680973) (115345272499) := rfl
  have hBridge7 : q11EdgeS003G005082P04LogH0 = N3.frac (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964) (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495) := rfl
  have hBridge8 : q11EdgeS003G005082P04LogP6 = N3.frac (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121) (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (46625795763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46625795762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (115345272499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115345272498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22093680973 : Int) * 1 < (0 : Int) * 115345272499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22093680972 rfl
  have hBridge16 : q11EdgeS003G005082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082P04LogY) = N3.frac (22093680973) (115345272499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22093680973) (115345272499))
  have hInt18 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22093680973 : Int) * (208930031325361098220385517976598293188281372276710756863844654314302619502411423003771655195036652389978401674964 : Int) * (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) = (-4616033457781424468106115679244319169478207661240294139947153790651670146264485984036284325619297890946080788967103457259972 : Int) * 115345272499 * 206349391596258845859088688619903160968200336505724334828373751338190147722496477346507763217910159221223869875495 := rfl
  have hBridge22 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0) = N3.frac (-4616033457781424468106115679244319169478207661240294139947153790651670146264485984036284325619297890946080788967103457259972) (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4616033457781424468106115679244319169478207661240294139947153790651670146264485984036284325619297890946080788967103457259972 : Int) * (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) = (-9232066915562848936212231358488638338956415322480588279894307581303340292528971968072568651238595781892161577934206914519944 : Int) * 1 * 23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) = N3.frac (-9232066915562848936212231358488638338956415322480588279894307581303340292528971968072568651238595781892161577934206914519944) (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (639730993709578800180398661308952457732998339597907698958700561315739770000235532793184275057864759222588592107641469442869686516867163751042499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22093680973 : Int) * (13527481336546111698766813862896001839056290329624851792626918317743457274671903629554030651394487150047852970682394569043121 : Int) * (639730993709578800180398661308952457732998339597907698958700561315739770000235532793184275057864759222588592107641469442869686516867163751042499 : Int) = (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 115345272499 * 5546226384918593231164435062044843604622314999537844205606592203606319125075905056431854891272606028251926823753382664786916769230001 := rfl
  have hBridge32 : ((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) = N3.frac (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733) (639730993709578800180398661308952457732998339597907698958700561315739770000235532793184275057864759222588592107641469442869686516867163751042499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (115345272499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22093680973 : Int) * (-22093680973 : Int) * (13304531887868565705001 : Int) = (488130738936702226729 : Int) * 115345272499 * 115345272499 := rfl
  have hBridge37 : (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) = N3.frac (488130738936702226729) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082P04LogY ^ 2) = (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogY) := pow_two q11EdgeS003G005082P04LogY
  have hBridge39 : (q11EdgeS003G005082P04LogY ^ 2) = N3.frac (488130738936702226729) (13304531887868565705001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13304531887868565705001 - (488130738936702226729 : Int) * 1) * (13304531887868565705001 : Int) = (12816401148931863478272 : Int) * 1 * 13304531887868565705001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2)) = N3.frac (12816401148931863478272) (13304531887868565705001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (639730993709578800180398661308952457732998339597907698958700561315739770000235532793184275057864759222588592107641469442869686516867163751042499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13304531887868565705001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (616259866328922443276589406481289296134283834241011781152631649552464402550480873128066686801652235140919491454168807613518381037138030496841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12816401148931863478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 13304531887868565705001 * (616259866328922443276589406481289296134283834241011781152631649552464402550480873128066686801652235140919491454168807613518381037138030496841728 : Int) = (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 639730993709578800180398661308952457732998339597907698958700561315739770000235532793184275057864759222588592107641469442869686516867163751042499 * (12816401148931863478272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))) = N3.frac (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733) (616259866328922443276589406481289296134283834241011781152631649552464402550480873128066686801652235140919491454168807613518381037138030496841728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (616259866328922443276589406481289296134283834241011781152631649552464402550480873128066686801652235140919491454168807613518381037138030496841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * (308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 : Int) = (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 1 * 616259866328922443276589406481289296134283834241011781152631649552464402550480873128066686801652235140919491454168807613518381037138030496841728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2)))) = N3.frac (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733) (308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G005082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((746012732209 : Int) * 68719476736 - (46625795763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746012732208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (46625795763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (746012732208 : Int) = (1 : Int) * 1099511627776 * (46625795763 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) / q11EdgeS003G005082P04LogDown) = N3.frac (1) (746012732208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9232066915562848936212231358488638338956415322480588279894307581303340292528971968072568651238595781892161577934206914519944 : Int) * 308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 - (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005) * (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) = (-19720312219919780101246682482218516883217079163462606628574777994883920810626595776133947220021915326565801283898118482506305074869181979774837073 : Int) * 23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 * 308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) = N3.frac (-19720312219919780101246682482218516883217079163462606628574777994883920810626595776133947220021915326565801283898118482506305074869181979774837073) (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19720312219919780101246682482218516883217079163462606628574777994883920810626595776133947220021915326565801283898118482506305074869181979774837073 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) * (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Int) = (4840935510480265160654994570074128067587983601511054923170002429632205008205819376527848773979650416374584308110893129533309446002110043995110353803267049630079 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogK : Rat) * L2.lo)) = N3.frac (4840935510480265160654994570074128067587983601511054923170002429632205008205819376527848773979650416374584308110893129533309446002110043995110353803267049630079) (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9232066915562848936212231358488638338956415322480588279894307581303340292528971968072568651238595781892161577934206914519944 : Int) * 308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 + (298871857017861437576177063006498026509330969931596486278706286924353790284657072037967527478173176664105245217867147716146537254236733 : Int) * 23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005) * (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) = (-19720312121292067285352408082080086091072730415383386551147937522910846125589844982197113447492631258768652984743387560610146328540824685876715183 : Int) * 23801426803673337164555822544671290336868528487876270874154286745122408494528420412100518394388816432672544895072287977512005 * 308129933164461221638294703240644648067141917120505890576315824776232201275240436564033343400826117570459745727084403806759190518569015248420864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) = N3.frac (-19720312121292067285352408082080086091072730415383386551147937522910846125589844982197113447492631258768652984743387560610146328540824685876715183) (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746012732208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19720312121292067285352408082080086091072730415383386551147937522910846125589844982197113447492631258768652984743387560610146328540824685876715183 : Int) * 746012732208 + (1 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) * (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) = (-19720312121223916385539131551554120338942235288005405782543222245644892796770840294196612007084290879322955387085736916475861509594619322595122863 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 * 746012732208 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) / q11EdgeS003G005082P04LogDown)) = N3.frac (-19720312121223916385539131551554120338942235288005405782543222245644892796770840294196612007084290879322955387085736916475861509594619322595122863) (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19720312121223916385539131551554120338942235288005405782543222245644892796770840294196612007084290879322955387085736916475861509594619322595122863 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560) * (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Int) = (4840935519892636196784872977419772898998914342585294041735915876238726133784312466596045246086436552172941022372391979862584127223547546897708233486869170509441 : Int) * 50841438972136101570318626034706366931078416324883471945092111088078313210414672033065501661136309399125858044968926628115266435563887515989442560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) / q11EdgeS003G005082P04LogDown)) + ((q11EdgeS003G005082P04LogK : Rat) * L2.hi)) = N3.frac (4840935519892636196784872977419772898998914342585294041735915876238726133784312466596045246086436552172941022372391979862584127223547546897708233486869170509441) (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1097769607879 : Int) * 4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 ≤ (4840935510480265160654994570074128067587983601511054923170002429632205008205819376527848773979650416374584308110893129533309446002110043995110353803267049630079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2886242008479843656892633661834572865666819008970202237358551757694249065319092314245301676663188416072905531307166786543603712945172682757426205593139941474304 rfl
  have hInt115 : (4840935510480265160654994570074128067587983601511054923170002429632205008205819376527848773979650416374584308110893129533309446002110043995110353803267049630079 : Int) * 1099511627776 < ((1097769607879 : Int)+1) * 4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962375447206353773748409623030459991377249930704506314533930149967028058171686802677601542668200953808329404927205030865460240031424866298573794406860058525695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogK : Rat) * L2.lo))) = N3.frac (1097769607879) 1099511627776 := root129_rdn_cert (1097769607879 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1097769610015 : Int)-1) * 4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 < (4840935519892636196784872977419772898998914342585294041735915876238726133784312466596045246086436552172941022372391979862584127223547546897708233486869170509441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99373285286644247829564523982976954314268918530400373572185062208237530556559578559932671707059923195831322016734953398312830997524918280993988786369085833215 rfl
  have hInt119 : (4840935519892636196784872977419772898998914342585294041735915876238726133784312466596045246086436552172941022372391979862584127223547546897708233486869170509441 : Int) * 1099511627776 ≤ (1097769610015 : Int) * 4848617455686197430641043284865032857044068939674708551892481907661277123490779116922903219331389369881234936234371817409063952976597549056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4749244170399553182811478760882055902729800021144308178320296845453039592934219538362970547624329446685403614217636864010751121979072630775006011213630914166784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) / q11EdgeS003G005082P04LogDown)) + ((q11EdgeS003G005082P04LogK : Rat) * L2.hi))) = N3.frac (1097769610015) 1099511627776 := root129_rup_cert (1097769610015 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082P04LogPositive.lo = N3.frac (1097769607879) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G005082P04LogPositive.hi = N3.frac (1097769610015) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1097769607879 : Int) * 1099511627776 = (1097769607879 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogK : Rat) * L2.lo))) = q11EdgeS003G005082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1097769610015 : Int) * 1099511627776 = (1097769610015 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082P04LogY * q11EdgeS003G005082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P04LogY) * q11EdgeS003G005082P04LogP6) / ((1 : Rat) - (q11EdgeS003G005082P04LogY ^ 2))))) + ((q11EdgeS003G005082P04LogUp - q11EdgeS003G005082P04LogDown) / q11EdgeS003G005082P04LogDown)) + ((q11EdgeS003G005082P04LogK : Rat) * L2.hi))) = q11EdgeS003G005082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082P04LogValue : QI := ⟨((1097769607879 : Rat) / 1099511627776), ((1097769610015 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G005082P04LogValue_exact : logI q11EdgeS003G005082P04LogArgument = q11EdgeS003G005082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P04LogArgument q11EdgeS003G005082P04LogK q11EdgeS003G005082P04LogPositive q11EdgeS003G005082P04LogValue q11EdgeS003G005082P04LogK_exact q11EdgeS003G005082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04LogArgument = N3.frac (6912048135821608516979326640162305104121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (6912048135821608516979326640162305104121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6912048135821608516979326640162305104120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P04LogPositive.lo = N3.frac (1097769607879) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G005082P04LogPositive.hi = N3.frac (1097769610015) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G005082P04LogValue.lo = N3.frac (1097769607879) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G005082P04LogValue.hi = N3.frac (1097769610015) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1097769607879 : Int) * 1099511627776 = (1097769607879 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G005082P04LogPositive.lo = q11EdgeS003G005082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1097769610015 : Int) * 1099511627776 = (1097769610015 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G005082P04LogPositive.hi = q11EdgeS003G005082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P04AtanMagnitude : Rat := ((82400371712775361739 : Rat) / 11055626505000000000)
def q11EdgeS003G005082P04AtanReduced : Rat := ((11055626505000000000 : Rat) / 82400371712775361739)
def q11EdgeS003G005082P04AtanRatio : Rat := ((-38177865692775361739 : Rat) / 340657113356101446956)
def q11EdgeS003G005082P04AtanDown : Rat := ((-123223633405 : Rat) / 1099511627776)
def q11EdgeS003G005082P04AtanUp : Rat := ((-30805908351 : Rat) / 274877906944)
def q11EdgeS003G005082P04AtanIndex : Nat := 1
theorem q11EdgeS003G005082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P04AtanArgument = q11EdgeS003G005082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P04AtanArgument = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (0 : Int) * 11055626505000000000 ≤ (82400371712775361739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82400371712775361739 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P04AtanMagnitude = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82400371712775361739 : Int) * 11055626505000000000 = (82400371712775361739 : Int) * 11055626505000000000 := rfl
  have hBridge11 : q11EdgeS003G005082P04AtanArgument = q11EdgeS003G005082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P04AtanMagnitude = q11EdgeS003G005082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P04AtanMagnitude = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt5 : (1 : Int) * 11055626505000000000 < (82400371712775361739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71344745207775361738 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11055626505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11055626505000000000 * (82400371712775361739 : Int) = (11055626505000000000 : Int) * 1 * (82400371712775361739 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P04AtanMagnitude) = N3.frac (11055626505000000000) (82400371712775361739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P04AtanReduced = N3.frac (11055626505000000000) (82400371712775361739) := rfl
  have hInt14 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11055626505000000000 : Int) * 82400371712775361739 = (11055626505000000000 : Int) * 82400371712775361739 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P04AtanMagnitude) = q11EdgeS003G005082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P04AtanIndex_exact : atIdx q11EdgeS003G005082P04AtanReduced = q11EdgeS003G005082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P04AtanReduced = N3.frac (11055626505000000000) (82400371712775361739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (82400371712775361739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82400371712775361738 rfl
  have hInt12 : (1 : Int) * 82400371712775361739 ≤ (11055626505000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6044640327224638261 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (82400371712775361739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82400371712775361738 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (11055626505000000000 : Int) * 8 < (3 : Int) * 82400371712775361739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158756103098326085216 rfl
  have hBridge25 : q11EdgeS003G005082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G005082P04AtanIndex]
theorem q11EdgeS003G005082P04AtanRatio_exact : (q11EdgeS003G005082P04AtanReduced - (q11EdgeS003G005082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P04AtanReduced * ((q11EdgeS003G005082P04AtanIndex : Rat) / 4)) = q11EdgeS003G005082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P04AtanReduced = N3.frac (11055626505000000000) (82400371712775361739) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G005082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G005082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329601486851101446956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11055626505000000000 : Int) * 4 - (1 : Int) * 82400371712775361739) * (329601486851101446956 : Int) = (-38177865692775361739 : Int) * 82400371712775361739 * 4 := rfl
  have hBridge16 : (q11EdgeS003G005082P04AtanReduced - ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-38177865692775361739) (329601486851101446956) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11055626505000000000 : Int) * (1 : Int) * (82400371712775361739 : Int) = (2763906626250000000 : Int) * 82400371712775361739 * 4 := rfl
  have hBridge22 : (q11EdgeS003G005082P04AtanReduced * ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2763906626250000000) (82400371712775361739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 82400371712775361739 + (2763906626250000000 : Int) * 1) * (82400371712775361739 : Int) = (85164278339025361739 : Int) * 1 * 82400371712775361739 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P04AtanReduced * ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (85164278339025361739) (82400371712775361739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (329601486851101446956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82400371712775361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340657113356101446956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85164278339025361739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-38177865692775361739 : Int) * 82400371712775361739 * (340657113356101446956 : Int) = (-38177865692775361739 : Int) * 329601486851101446956 * (85164278339025361739 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P04AtanReduced - ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P04AtanReduced * ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-38177865692775361739) (340657113356101446956) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P04AtanRatio = N3.frac (-38177865692775361739) (340657113356101446956) := rfl
  have hInt35 : (340657113356101446956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (340657113356101446956 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-38177865692775361739 : Int) * 340657113356101446956 = (-38177865692775361739 : Int) * 340657113356101446956 := rfl
  have hBridge38 : ((q11EdgeS003G005082P04AtanReduced - ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P04AtanReduced * ((q11EdgeS003G005082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P04AtanDown_exact : rdn q11EdgeS003G005082P04AtanRatio = q11EdgeS003G005082P04AtanDown := by
  have hBridge1 : q11EdgeS003G005082P04AtanRatio = N3.frac (-38177865692775361739) (340657113356101446956) := rfl
  have hInt2 : 0 < (340657113356101446956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123223633405 : Int) * 340657113356101446956 ≤ (-38177865692775361739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120830010941077102716 rfl
  have hInt4 : (-38177865692775361739 : Int) * 1099511627776 < ((-123223633405 : Int)+1) * 340657113356101446956 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219827102415024344239 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P04AtanRatio) = N3.frac (-123223633405) 1099511627776 := root129_rdn_cert (-123223633405 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123223633405 : Int) * 1099511627776 = (-123223633405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P04AtanRatio) = q11EdgeS003G005082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P04AtanUp_exact : rup q11EdgeS003G005082P04AtanRatio = q11EdgeS003G005082P04AtanUp := by
  have hBridge1 : q11EdgeS003G005082P04AtanRatio = N3.frac (-38177865692775361739) (340657113356101446956) := rfl
  have hInt2 : 0 < (340657113356101446956 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123223633404 : Int)-1) * 340657113356101446956 < (-38177865692775361739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120830010941077102715 rfl
  have hInt4 : (-38177865692775361739 : Int) * 1099511627776 ≤ (-123223633404 : Int) * 340657113356101446956 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219827102415024344240 rfl
  have hBridge5 : (rup q11EdgeS003G005082P04AtanRatio) = N3.frac (-123223633404) 1099511627776 := root129_rup_cert (-123223633404 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P04AtanUp = N3.frac (-30805908351) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123223633404 : Int) * 274877906944 = (-30805908351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P04AtanRatio) = q11EdgeS003G005082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P04AtanH0 : Rat := ((1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G005082P04AtanH1 : Rat := ((489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G005082P04AtanH2 : Rat := ((1213546412812570436876243928711034614576091472394954323296302878470683824893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G005082P04AtanH3 : Rat := ((143289743786420250608097719970884601152746891017199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G005082P04AtanH4 : Rat := ((13161527441295152434721711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G005082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P04AtanP1 : Rat := ((15184063829529831894025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082P04AtanP2 : Rat := ((230555794379236143836311849279376118830700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082P04AtanP3 : Rat := ((3500773898122276853488773182628605078297889315200616705461501265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082P04AtanP4 : Rat := ((53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082P04AtanP5 : Rat := ((807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082P04AtanP6 : Rat := ((12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082P04AtanH6_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 6 0 = q11EdgeS003G005082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P04AtanH5_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 5 1 = q11EdgeS003G005082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15184063829529831894025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH6)) = q11EdgeS003G005082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 5 0 q11EdgeS003G005082P04AtanH6 q11EdgeS003G005082P04AtanH5 q11EdgeS003G005082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_285fb23b0bf47a7e : q11EdgeS003G005082P04AtanH4 = N3.frac (13161527441295152434721711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanH4_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 4 2 = q11EdgeS003G005082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH4 = N3.frac (13161527441295152434721711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_285fb23b0bf47a7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15184063829529831894025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15184063829529831894025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH5) = N3.frac (-15184063829529831894025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15184063829529831894025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13161527441295152434721711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH5)) = N3.frac (13161527441295152434721711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13161527441295152434721711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13161527441295152434721711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH5)) = q11EdgeS003G005082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 4 1 q11EdgeS003G005082P04AtanH5 q11EdgeS003G005082P04AtanH4 q11EdgeS003G005082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a92226df12861b9 : q11EdgeS003G005082P04AtanH3 = N3.frac (143289743786420250608097719970884601152746891017199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanH3_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 3 3 = q11EdgeS003G005082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH3 = N3.frac (143289743786420250608097719970884601152746891017199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a92226df12861b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH4 = N3.frac (13161527441295152434721711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_285fb23b0bf47a7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15184063829529831894025 : Int) * (13161527441295152434721711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-199845472762734042009582638289631113312918676775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH4) = N3.frac (-199845472762734042009582638289631113312918676775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-199845472762734042009582638289631113312918676775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143289743786420250608097719970884601152746891017199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH4)) = N3.frac (143289743786420250608097719970884601152746891017199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143289743786420250608097719970884601152746891017199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143289743786420250608097719970884601152746891017199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH4)) = q11EdgeS003G005082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 3 2 q11EdgeS003G005082P04AtanH4 q11EdgeS003G005082P04AtanH3 q11EdgeS003G005082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_29418ed42ea8dbb9 : q11EdgeS003G005082P04AtanH2 = N3.frac (1213546412812570436876243928711034614576091472394954323296302878470683824893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanH2_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 2 4 = q11EdgeS003G005082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH2 = N3.frac (1213546412812570436876243928711034614576091472394954323296302878470683824893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29418ed42ea8dbb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH3 = N3.frac (143289743786420250608097719970884601152746891017199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a92226df12861b9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15184063829529831894025 : Int) * (143289743786420250608097719970884601152746891017199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2175720615769980704996247860761583378470973627969922936394043805020335975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH3) = N3.frac (-2175720615769980704996247860761583378470973627969922936394043805020335975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2175720615769980704996247860761583378470973627969922936394043805020335975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213546412812570436876243928711034614576091472394954323296302878470683824893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH3)) = N3.frac (1213546412812570436876243928711034614576091472394954323296302878470683824893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213546412812570436876243928711034614576091472394954323296302878470683824893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213546412812570436876243928711034614576091472394954323296302878470683824893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH3)) = q11EdgeS003G005082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 2 3 q11EdgeS003G005082P04AtanH3 q11EdgeS003G005082P04AtanH2 q11EdgeS003G005082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf666e373df406bf : q11EdgeS003G005082P04AtanH1 = N3.frac (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanH1_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 1 5 = q11EdgeS003G005082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH1 = N3.frac (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf666e373df406bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH2 = N3.frac (1213546412812570436876243928711034614576091472394954323296302878470683824893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29418ed42ea8dbb9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15184063829529831894025 : Int) * (1213546412812570436876243928711034614576091472394954323296302878470683824893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3685313238448605704295006381844187461925732248189152871954246847676147087566670580335397926592865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH2) = N3.frac (-3685313238448605704295006381844187461925732248189152871954246847676147087566670580335397926592865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3685313238448605704295006381844187461925732248189152871954246847676147087566670580335397926592865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH2)) = N3.frac (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH2)) = q11EdgeS003G005082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 1 4 q11EdgeS003G005082P04AtanH2 q11EdgeS003G005082P04AtanH1 q11EdgeS003G005082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8126ef8505dbcfa : q11EdgeS003G005082P04AtanH0 = N3.frac (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanH0_exact : hsum (-q11EdgeS003G005082P04AtanDown ^ 2) 0 6 = q11EdgeS003G005082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge8 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (-15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P04AtanH0 = N3.frac (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8126ef8505dbcfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P04AtanH1 = N3.frac (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf666e373df406bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15184063829529831894025 : Int) * (489727692059281623328955007743322351011299012416197636985812364559256609567761296474968844155756191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7436056535316461971153849436513052683654559927014640863395632096478092169634714340105006534737777920607824693783649658775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH1) = N3.frac (-7436056535316461971153849436513052683654559927014640863395632096478092169634714340105006534737777920607824693783649658775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7436056535316461971153849436513052683654559927014640863395632096478092169634714340105006534737777920607824693783649658775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH1)) = N3.frac (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P04AtanDown ^ 2)) * q11EdgeS003G005082P04AtanH1)) = q11EdgeS003G005082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P04AtanDown ^ 2) 0 5 q11EdgeS003G005082P04AtanH1 q11EdgeS003G005082P04AtanH0 q11EdgeS003G005082P04AtanH1_exact hBridge33
theorem q11EdgeS003G005082P04AtanP0_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff052e1ea00a3002 : q11EdgeS003G005082P04AtanP1 = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP1_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP1 = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff052e1ea00a3002
  have hBridge2 : q11EdgeS003G005082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP0 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15184063829529831894025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15184063829529831894025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP0 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 0 q11EdgeS003G005082P04AtanP0 q11EdgeS003G005082P04AtanP1 q11EdgeS003G005082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1cc0ce94a0a080f3 : q11EdgeS003G005082P04AtanP2 = N3.frac (230555794379236143836311849279376118830700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP2_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP2 = N3.frac (230555794379236143836311849279376118830700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cc0ce94a0a080f3
  have hBridge2 : q11EdgeS003G005082P04AtanP1 = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ff052e1ea00a3002
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15184063829529831894025 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (230555794379236143836311849279376118830700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP1 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (230555794379236143836311849279376118830700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230555794379236143836311849279376118830700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (230555794379236143836311849279376118830700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP1 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 1 q11EdgeS003G005082P04AtanP1 q11EdgeS003G005082P04AtanP2 q11EdgeS003G005082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7f64622edd006f5 : q11EdgeS003G005082P04AtanP3 = N3.frac (3500773898122276853488773182628605078297889315200616705461501265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP3_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP3 = N3.frac (3500773898122276853488773182628605078297889315200616705461501265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f64622edd006f5
  have hBridge2 : q11EdgeS003G005082P04AtanP2 = N3.frac (230555794379236143836311849279376118830700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cc0ce94a0a080f3
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230555794379236143836311849279376118830700625 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3500773898122276853488773182628605078297889315200616705461501265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP2 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (3500773898122276853488773182628605078297889315200616705461501265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3500773898122276853488773182628605078297889315200616705461501265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3500773898122276853488773182628605078297889315200616705461501265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP2 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 2 q11EdgeS003G005082P04AtanP2 q11EdgeS003G005082P04AtanP3 q11EdgeS003G005082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6bf71a14f93925d : q11EdgeS003G005082P04AtanP4 = N3.frac (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP4_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP4 = N3.frac (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6bf71a14f93925d
  have hBridge2 : q11EdgeS003G005082P04AtanP3 = N3.frac (3500773898122276853488773182628605078297889315200616705461501265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7f64622edd006f5
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3500773898122276853488773182628605078297889315200616705461501265625 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP3 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP3 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 3 q11EdgeS003G005082P04AtanP3 q11EdgeS003G005082P04AtanP4 q11EdgeS003G005082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e61841bc573fa679 : q11EdgeS003G005082P04AtanP5 = N3.frac (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP5_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP5 = N3.frac (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61841bc573fa679
  have hBridge2 : q11EdgeS003G005082P04AtanP4 = N3.frac (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6bf71a14f93925d
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53155974321840616655178221676265587634534435094761568114923681091317006355411028375390625 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP4 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP4 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 4 q11EdgeS003G005082P04AtanP4 q11EdgeS003G005082P04AtanP5 q11EdgeS003G005082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac0454428217587c : q11EdgeS003G005082P04AtanP6 = N3.frac (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanP6_exact : (q11EdgeS003G005082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P04AtanP6 = N3.frac (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac0454428217587c
  have hBridge2 : q11EdgeS003G005082P04AtanP5 = N3.frac (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61841bc573fa679
  have hBridge3 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-123223633405 : Int) * (-123223633405 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15184063829529831894025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P04AtanDown ^ 2) = (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanDown) := pow_two q11EdgeS003G005082P04AtanDown
  have hBridge10 : (q11EdgeS003G005082P04AtanDown ^ 2) = N3.frac (15184063829529831894025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (807123707023676642610631680149715094513631093862652313038473333144306864994697282841441810279709358542978515625 : Int) * (15184063829529831894025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P04AtanP5 * (q11EdgeS003G005082P04AtanDown ^ 2)) = N3.frac (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P04AtanP5 * (q11EdgeS003G005082P04AtanDown ^ 2)) = q11EdgeS003G005082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P04AtanDown ^ 2) 5 q11EdgeS003G005082P04AtanP5 q11EdgeS003G005082P04AtanP6 q11EdgeS003G005082P04AtanP5_exact hBridge19
def q11EdgeS003G005082P04AtanSeries : QI := ⟨((-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145 : Rat) / (9009 * 2 ^ 520)), ((-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G005082P04AtanShifted : QI := ⟨((1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G005082P04AtanPositive : QI := ⟨((21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G005082P04AtanValue : QI := ⟨((395115882345 : Rat) / 274877906944), ((790231764691 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1eea6a3b41f756d6 : q11EdgeS003G005082P04AtanSeries.lo = N3.frac (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4511c3bfaa3691ba : q11EdgeS003G005082P04AtanSeries.hi = N3.frac (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanSeries_exact : atser q11EdgeS003G005082P04AtanRatio = q11EdgeS003G005082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P04AtanRatio q11EdgeS003G005082P04AtanDown q11EdgeS003G005082P04AtanUp q11EdgeS003G005082P04AtanH0 q11EdgeS003G005082P04AtanP6 q11EdgeS003G005082P04AtanSeries
    q11EdgeS003G005082P04AtanDown_exact q11EdgeS003G005082P04AtanUp_exact q11EdgeS003G005082P04AtanH0_exact q11EdgeS003G005082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04AtanDown = N3.frac (-123223633405) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P04AtanUp = N3.frac (-30805908351) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P04AtanH0 = N3.frac (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8126ef8505dbcfa
  have hBridge7 : q11EdgeS003G005082P04AtanP6 = N3.frac (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac0454428217587c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-123223633405 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123223633404 rfl
  have hBridge11 : q11EdgeS003G005082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-123223633405 : Int) * (1782063108978911190660398136761574176226831554503637253528251301986190709888036233538239223288397739264473073483330363250793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-219592291245391916433988959855653270182089957596842473667866281246660312407660085436872956099681461612956204347403527059721200707540165 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) = N3.frac (-219592291245391916433988959855653270182089957596842473667866281246660312407660085436872956099681461612956204347403527059721200707540165) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G005082P04AtanDown) = N3.frac (123223633405) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-123223633405) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (123223633405 : Int) * (12255417885774241638061086416476330274955133783859891929052049651404758234836672204123269366625817491787555345489017949423476806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) = N3.frac (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat)) = N3.frac (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-219592291245391916433988959855653270182089957596842473667866281246660312407660085436872956099681461612956204347403527059721200707540165 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) - (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat))) = N3.frac (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-219592291245391916433988959855653270182089957596842473667866281246660312407660085436872956099681461612956204347403527059721200707540165 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1510157120781725316200326007579904473660774258205081828948428035408557972002168995731039073863166276416466318033686868253223337122004444580078125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3451120278772520617897428999817643987442137993919201445669057535222947843979957710201831053833961820347505426136177852364450535955899975070797181535986722126895 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) + (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat))) = N3.frac (-3451120278772520617897428999817643987442137993919201445669057535222947843979957710201831053833961820347505426136177852364450535955899975070797181535986722126895) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30805908351 : Int) * 1099511627776 - (-123223633405 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G005082P04AtanUp - q11EdgeS003G005082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3451120278772520617897428999817643987442137993919201445669057535222947843979957710201831053833961820347505426136177852364450535955899975070797181535986722126895 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) + (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P04AtanUp - q11EdgeS003G005082P04AtanDown)) = N3.frac (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G005082P04AtanSeries.lo = N3.frac (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eea6a3b41f756d6
  have hBridge53 : q11EdgeS003G005082P04AtanSeries.hi = N3.frac (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4511c3bfaa3691ba
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) - (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat))) = q11EdgeS003G005082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G005082P04AtanDown * q11EdgeS003G005082P04AtanH0) + (((-q11EdgeS003G005082P04AtanDown) * q11EdgeS003G005082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P04AtanUp - q11EdgeS003G005082P04AtanDown)) = q11EdgeS003G005082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e620942e5d70aee2 : q11EdgeS003G005082P04AtanShifted.lo = N3.frac (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cfd9cfd99529268b : q11EdgeS003G005082P04AtanShifted.hi = N3.frac (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanShifted_exact : atanS q11EdgeS003G005082P04AtanReduced = q11EdgeS003G005082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P04AtanReduced q11EdgeS003G005082P04AtanRatio q11EdgeS003G005082P04AtanIndex q11EdgeS003G005082P04AtanSeries q11EdgeS003G005082P04AtanShifted
    q11EdgeS003G005082P04AtanIndex_exact q11EdgeS003G005082P04AtanRatio_exact q11EdgeS003G005082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082P04AtanSeries.lo = N3.frac (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eea6a3b41f756d6
  have hBridge9 : q11EdgeS003G005082P04AtanSeries.hi = N3.frac (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4511c3bfaa3691ba
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3451120278774613695666832471105897639288643741519695278790929778637870365237033971551026060062045040503879774595291074681245225955298942616048279696174710408145 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G005082P04AtanSeries.lo) = N3.frac (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3451120278744396785207632225805127177998931358670712325001788810124857698930692736206803785362297982665006426967998971541977783690234884257902473373662353931311 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G005082P04AtanSeries.hi) = N3.frac (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082P04AtanShifted.lo = N3.frac (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e620942e5d70aee2
  have hBridge21 : q11EdgeS003G005082P04AtanShifted.hi = N3.frac (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfd9cfd99529268b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G005082P04AtanSeries.lo) = q11EdgeS003G005082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G005082P04AtanSeries.hi) = q11EdgeS003G005082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_066cf2e341e2a701 : q11EdgeS003G005082P04AtanPositive.lo = N3.frac (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4df8219c193a5dac : q11EdgeS003G005082P04AtanPositive.hi = N3.frac (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P04AtanPositive_exact : atanP q11EdgeS003G005082P04AtanMagnitude = q11EdgeS003G005082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P04AtanMagnitude q11EdgeS003G005082P04AtanReduced q11EdgeS003G005082P04AtanShifted q11EdgeS003G005082P04AtanPositive
    q11EdgeS003G005082P04AtanReduced_exact q11EdgeS003G005082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04AtanMagnitude = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (1 : Int) * 11055626505000000000 < (82400371712775361739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71344745207775361738 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P04AtanShifted.lo = N3.frac (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e620942e5d70aee2
  have hBridge24 : q11EdgeS003G005082P04AtanShifted.hi = N3.frac (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfd9cfd99529268b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1966585060078845197104515938040777047357062042273192290058732321274686169165090678596805138126808357355170892061412733045418436410712126379098995797789903070799077874041910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P04AtanShifted.hi) = N3.frac (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1966585060064436651361982632195093413451658749069882646654953619906352493427911896778403404137580804363091401671583504060081224451641010213841428243124431173224901361860315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P04AtanShifted.lo) = N3.frac (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P04AtanPositive.lo = N3.frac (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_066cf2e341e2a701
  have hBridge46 : q11EdgeS003G005082P04AtanPositive.hi = N3.frac (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4df8219c193a5dac
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P04AtanShifted.hi) = q11EdgeS003G005082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P04AtanShifted.lo) = q11EdgeS003G005082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P04AtanValue_exact : atanI q11EdgeS003G005082P04AtanArgument = q11EdgeS003G005082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P04AtanArgument q11EdgeS003G005082P04AtanMagnitude q11EdgeS003G005082P04AtanPositive q11EdgeS003G005082P04AtanValue
    q11EdgeS003G005082P04AtanMagnitude_exact q11EdgeS003G005082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04AtanArgument = N3.frac (82400371712775361739) (11055626505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11055626505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11055626504999999999 rfl
  have hInt7 : (0 : Int) * 11055626505000000000 ≤ (82400371712775361739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82400371712775361739 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P04AtanPositive.lo = N3.frac (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_066cf2e341e2a701
  have hBridge10 : q11EdgeS003G005082P04AtanPositive.hi = N3.frac (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4df8219c193a5dac
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1580463529380 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 571224426000073980018965278143307422854269541123639194590634888990239125231981979235083901048067458591889577211244418656711231276774643916512311506506153672957197164899991552 rfl
  have hInt13 : (21194787918381651732868452689824621409572370771658734267829050005397930985019610974011800809573078994131505933936440361364810779049019969028004776180825041072685841858104101627 : Int) * 1099511627776 < ((1580463529380 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14173763567268097073455447711216612958305594555277346149636851078598795560672874553236606229833967817294279491441349921204307900834166109092206041019838038327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P04AtanPositive.lo) = N3.frac (1580463529380) 1099511627776 := root129_rdn_cert (1580463529380 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1580463529382 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1668600097051081384905933293116508784902409907283677698703041167113417505726858744498795056765126978631310329017083803974288411303335549028207120021683750813317128443444330495 rfl
  have hInt17 : (21194787918396060278684710935636645898745146129808843513138628027248269587477927185668147716991830829785943874980679766729578836351354056892567439396045216735303610132917417221 : Int) * 1099511627776 ≤ (1580463529382 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13076387896217089668568479696243411596257454189117307645524444800475617180177997787972895074116908297254858739635510535886730720807605203980511232504660441186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G005082P04AtanPositive.hi) = N3.frac (1580463529382) 1099511627776 := root129_rup_cert (1580463529382 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P04AtanValue.lo = N3.frac (395115882345) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G005082P04AtanValue.hi = N3.frac (790231764691) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580463529380 : Int) * 274877906944 = (395115882345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P04AtanPositive.lo) = q11EdgeS003G005082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580463529382 : Int) * 549755813888 = (790231764691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P04AtanPositive.hi) = q11EdgeS003G005082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P04 : EV := ⟨⟨((-276411420709 : Rat) / 549755813888), ((-552822839673 : Rat) / 1099511627776)⟩, ⟨((1097769607879 : Rat) / 2199023255552), ((1097769610015 : Rat) / 2199023255552)⟩, ⟨((395115882345 : Rat) / 274877906944), ((790231764691 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G005082P04AtU_exact : edge q11EdgeS003G005082P04U q11EdgeS003G005082Y = q11EdgeS003G005082P04 := by
  refine q11Edge082_exact q11EdgeS003G005082P04U q11EdgeS003G005082Y q11EdgeS003G005082P04LogArgument q11EdgeS003G005082P04AtanArgument q11EdgeS003G005082P04LogValue q11EdgeS003G005082P04AtanValue q11EdgeS003G005082P04
    q11EdgeS003G005082P04LogArgument_exact q11EdgeS003G005082P04AtanArgument_exact q11EdgeS003G005082P04LogValue_exact q11EdgeS003G005082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P04U = N3.frac (82400371712775361739) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (82400371712775361739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82400371712775361739 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P04LogValue.lo = N3.frac (1097769607879) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G005082P04LogValue.hi = N3.frac (1097769610015) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1097769607879 : Int) * (2199023255552 : Int) = (1097769607879 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) = N3.frac (1097769607879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1097769610015 : Int) * (2199023255552 : Int) = (1097769610015 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) = N3.frac (1097769610015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P04AtanValue.lo = N3.frac (395115882345) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G005082P04AtanValue.hi = N3.frac (790231764691) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1097769607879 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1101253647673 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1101253647673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (82400371712775361739 : Int) * (-1101253647673 : Int) * (110976237607964845322650255360000 : Int) = (-90743709918304953769515830583347 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90743709918304953769515830583347) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (395115882345 : Int) * (43350092815611267704160256 : Int) = (13650792566874511106953125 : Int) * 10093230012713761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.lo) = N3.frac (13650792566874511106953125) (43350092815611267704160256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43350092815611267704160256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90743709918304953769515830583347 : Int) * 43350092815611267704160256 + (13650792566874511106953125 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (-55797680947106205335715830583347 : Int) * 110976237607964845322650255360000 * 43350092815611267704160256 := rfl
  have hBridge57 : ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.lo)) = N3.frac (-55797680947106205335715830583347) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1097769610015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1101253645537 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1101253645537) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (82400371712775361739 : Int) * (-1101253645537 : Int) * (110976237607964845322650255360000 : Int) = (-90743709742297759791027657908843 : Int) * 50466150063568805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) - (1 : Rat))) = N3.frac (-90743709742297759791027657908843) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (790231764691 : Int) * (86700185631222535408320512 : Int) = (27301585133783571046734375 : Int) * 10093230012713761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.hi) = N3.frac (27301585133783571046734375) (86700185631222535408320512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86700185631222535408320512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110976237607964845322650255360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-90743709742297759791027657908843 : Int) * 86700185631222535408320512 + (27301585133783571046734375 : Int) * 110976237607964845322650255360000) * (110976237607964845322650255360000 : Int) = (-55797680771054788851207657908843 : Int) * 110976237607964845322650255360000 * 86700185631222535408320512 := rfl
  have hBridge77 : ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.hi)) = N3.frac (-55797680771054788851207657908843) (110976237607964845322650255360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-552822841418 : Int) * 110976237607964845322650255360000 ≤ (-55797680947106205335715830583347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35592154098971727490780892233728 rfl
  have hInt80 : (-55797680947106205335715830583347 : Int) * 1099511627776 < ((-552822841418 : Int)+1) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75384083508993117831869363126271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.lo))) = N3.frac (-552822841418) 1099511627776 := root129_rdn_cert (-552822841418 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110976237607964845322650255360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-552822839673 : Int)-1) * 110976237607964845322650255360000 < (-55797680771054788851207657908843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63613276960381908907911997816831 rfl
  have hInt84 : (-55797680771054788851207657908843 : Int) * 1099511627776 ≤ (-552822839673 : Int) * 110976237607964845322650255360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47362960647582936414738257543168 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.hi))) = N3.frac (-552822839673) 1099511627776 := root129_rup_cert (-552822839673 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P04.g.lo = N3.frac (-276411420709) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-552822841418 : Int) * 549755813888 = (-276411420709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.lo))) = q11EdgeS003G005082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P04.g.hi = N3.frac (-552822839673) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-552822839673 : Int) * 1099511627776 = (-552822839673 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P04AtanValue.hi))) = q11EdgeS003G005082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P04.l.lo = N3.frac (1097769607879) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1097769607879 : Int) * 2199023255552 = (1097769607879 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.lo) = q11EdgeS003G005082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P04.l.hi = N3.frac (1097769610015) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1097769610015 : Int) * 2199023255552 = (1097769610015 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P04LogValue.hi) = q11EdgeS003G005082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P04.a.lo = N3.frac (395115882345) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395115882345 : Int) * 274877906944 = (395115882345 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G005082P04AtanValue.lo = q11EdgeS003G005082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P04.a.hi = N3.frac (790231764691) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (790231764691 : Int) * 549755813888 = (790231764691 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G005082P04AtanValue.hi = q11EdgeS003G005082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P04_exact : edge (q11EdgeS003G005082X - pinnedEdge 4) q11EdgeS003G005082Y = q11EdgeS003G005082P04 := by
  rw [q11EdgeS003G005082P04U_exact]
  exact q11EdgeS003G005082P04AtU_exact

end Li2Lean.P0.Q11Data
end
