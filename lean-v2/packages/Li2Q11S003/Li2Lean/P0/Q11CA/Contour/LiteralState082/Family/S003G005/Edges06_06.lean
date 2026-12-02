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
def q11EdgeS003G005082P06U : Rat := ((69783834196883160489 : Rat) / 50466150063568805000)
def q11EdgeS003G005082P06LogArgument : Rat := ((4992010392636138131707448536137330719121 : Rat) / 2546832302238645700942492969128025000000)
def q11EdgeS003G005082P06AtanArgument : Rat := ((23261278065627720163 : Rat) / 3685208835000000000)
theorem q11EdgeS003G005082P06U_exact : q11EdgeS003G005082X - pinnedEdge 6 = q11EdgeS003G005082P06U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (32 : Int) * 50466150063568805000) * (50466150063568805000 : Int) = (69783834196883160489 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 6) = N3.frac (69783834196883160489) (50466150063568805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P06U = N3.frac (69783834196883160489) (50466150063568805000) := rfl
  have hInt9 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (69783834196883160489 : Int) * 50466150063568805000 = (69783834196883160489 : Int) * 50466150063568805000 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 6) = q11EdgeS003G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P06LogArgument_exact : q11EdgeS003G005082P06U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P06LogArgument := by
  have hBridge1 : q11EdgeS003G005082P06U = N3.frac (69783834196883160489) (50466150063568805000) := rfl
  have hInt2 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69783834196883160489 : Int) * (69783834196883160489 : Int) * (2546832302238645700942492969128025000000 : Int) = (4869783515218079616682448536137330719121 : Int) * 50466150063568805000 * 50466150063568805000 := rfl
  have hBridge6 : (q11EdgeS003G005082P06U * q11EdgeS003G005082P06U) = N3.frac (4869783515218079616682448536137330719121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06U ^ 2) = (q11EdgeS003G005082P06U * q11EdgeS003G005082P06U) := pow_two q11EdgeS003G005082P06U
  have hBridge8 : (q11EdgeS003G005082P06U ^ 2) = N3.frac (4869783515218079616682448536137330719121) (2546832302238645700942492969128025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4869783515218079616682448536137330719121 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 2546832302238645700942492969128025000000) * (2546832302238645700942492969128025000000 : Int) = (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P06U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P06LogArgument = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := rfl
  have hInt23 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 = (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 := rfl
  have hBridge26 : ((q11EdgeS003G005082P06U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P06AtanArgument_exact : q11EdgeS003G005082P06U / q11EdgeS003G005082Y = q11EdgeS003G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P06U = N3.frac (69783834196883160489) (50466150063568805000) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (69783834196883160489 : Int) * 10093230012713761 * (3685208835000000000 : Int) = (23261278065627720163 : Int) * 50466150063568805000 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P06U / q11EdgeS003G005082Y) = N3.frac (23261278065627720163) (3685208835000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P06AtanArgument = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hInt10 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23261278065627720163 : Int) * 3685208835000000000 = (23261278065627720163 : Int) * 3685208835000000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P06U / q11EdgeS003G005082Y) = q11EdgeS003G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P06LogK : Int := 1
def q11EdgeS003G005082P06LogDown : Rat := ((1077568685589 : Rat) / 1099511627776)
def q11EdgeS003G005082P06LogUp : Rat := ((538784342795 : Rat) / 549755813888)
def q11EdgeS003G005082P06LogY : Rat := ((-21942942187 : Rat) / 2177080313365)
theorem q11EdgeS003G005082P06LogK_exact : logRed q11EdgeS003G005082P06LogArgument = q11EdgeS003G005082P06LogK := by
  have hBridge1 : q11EdgeS003G005082P06LogArgument = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := rfl
  have hInt2 : (2546832302238645700942492969128025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (773454720457233944408780165388636487281 : Int) * 4992010392636138131707448536137330719121 + (-1516037785197760925443110824137473264284 : Int) * 2546832302238645700942492969128025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P06LogArgument.num = (4992010392636138131707448536137330719121 : Int) ∧ q11EdgeS003G005082P06LogArgument.den = (2546832302238645700942492969128025000000 : Nat) := N3.canonical hInt2 (773454720457233944408780165388636487281) (-1516037785197760925443110824137473264284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 4992010392636138131707448536137330719121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4992010392636138131707448536137330719121 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4992010392636138131707448536137330719121 = 131 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4992010392636138131707448536137330719121 : Int) * 1 * (5093664604477291401884985938256050000000 : Int) = (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P06LogArgument / pow2z (1 : Int)) = N3.frac (4992010392636138131707448536137330719121) (5093664604477291401884985938256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4992010392636138131707448536137330719121 : Int) * 3 ≤ (4 : Int) * 5093664604477291401884985938256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5398627240000751212417598144612207842637 rfl
  have hBridge42 : (q11EdgeS003G005082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (5093664604477291401884985938256050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5093664604477291401884985938256049999999 rfl
  have hInt45 : (2 : Int) * 5093664604477291401884985938256050000000 ≤ (4992010392636138131707448536137330719121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4788701968953831591352373731899892157363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4992010392636138131707448536137330719121 : Int) - (Nat.log2 2546832302238645700942492969128025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G005082P06LogDown_exact : rdn (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK) = q11EdgeS003G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogArgument = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093664604477291401884985938256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992010392636138131707448536137330719121 : Int) * 1 * (5093664604477291401884985938256050000000 : Int) = (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK) = N3.frac (4992010392636138131707448536137330719121) (5093664604477291401884985938256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5093664604477291401884985938256050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077568685589 : Int) * 5093664604477291401884985938256050000000 ≤ (4992010392636138131707448536137330719121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4260660547904763751785149033315907904896 rfl
  have hInt18 : (4992010392636138131707448536137330719121 : Int) * 1099511627776 < ((1077568685589 : Int)+1) * 5093664604477291401884985938256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 833004056572527650099836904940142095103 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK)) = N3.frac (1077568685589) 1099511627776 := root129_rdn_cert (1077568685589 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P06LogDown = N3.frac (1077568685589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077568685589 : Int) * 1099511627776 = (1077568685589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK)) = q11EdgeS003G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P06LogUp_exact : rup (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK) = q11EdgeS003G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogArgument = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := rfl
  have hInt10 : (2546832302238645700942492969128025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5093664604477291401884985938256050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4992010392636138131707448536137330719121 : Int) * 1 * (5093664604477291401884985938256050000000 : Int) = (4992010392636138131707448536137330719121 : Int) * 2546832302238645700942492969128025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK) = N3.frac (4992010392636138131707448536137330719121) (5093664604477291401884985938256050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5093664604477291401884985938256050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077568685590 : Int)-1) * 5093664604477291401884985938256050000000 < (4992010392636138131707448536137330719121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4260660547904763751785149033315907904895 rfl
  have hInt18 : (4992010392636138131707448536137330719121 : Int) * 1099511627776 ≤ (1077568685590 : Int) * 5093664604477291401884985938256050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 833004056572527650099836904940142095104 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK)) = N3.frac (1077568685590) 1099511627776 := root129_rup_cert (1077568685590 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P06LogUp = N3.frac (538784342795) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077568685590 : Int) * 549755813888 = (538784342795 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P06LogArgument / pow2z q11EdgeS003G005082P06LogK)) = q11EdgeS003G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P06LogY_exact : logCoordinate q11EdgeS003G005082P06LogDown = q11EdgeS003G005082P06LogY := by
  have hBridge1 : q11EdgeS003G005082P06LogDown = N3.frac (1077568685589) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1077568685589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21942942187 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P06LogDown - (1 : Rat)) = N3.frac (-21942942187) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1077568685589 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2177080313365 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P06LogDown + (1 : Rat)) = N3.frac (2177080313365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21942942187 : Int) * 1099511627776 * (2177080313365 : Int) = (-21942942187 : Int) * 1099511627776 * (2177080313365 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P06LogDown - (1 : Rat)) / (q11EdgeS003G005082P06LogDown + (1 : Rat))) = N3.frac (-21942942187) (2177080313365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P06LogDown = ((q11EdgeS003G005082P06LogDown - (1 : Rat)) / (q11EdgeS003G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P06LogDown = N3.frac (-21942942187) (2177080313365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt23 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21942942187 : Int) * 2177080313365 = (-21942942187 : Int) * 2177080313365 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P06LogDown = q11EdgeS003G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P06LogH0 : Rat := ((1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812 : Rat) / 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125)
def q11EdgeS003G005082P06LogH1 : Rat := ((116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623 : Rat) / 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125)
def q11EdgeS003G005082P06LogH2 : Rat := ((14758473810692321211694186808401261517056110916759136980784835528284376672992 : Rat) / 73787014453439442545628514414434069090108422327474962650463505428129104328125)
def q11EdgeS003G005082P06LogH3 : Rat := ((2224166593052295419227048635841749990096171952801343 : Rat) / 15567935986044626957224203032682925653511808164633125)
def q11EdgeS003G005082P06LogH4 : Rat := ((52140799033662310792942196 : Rat) / 469228190393303213164699275)
def q11EdgeS003G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P06LogP1 : Rat := ((481492711822024342969 : Rat) / 4739678690841446597623225)
def q11EdgeS003G005082P06LogP2 : Rat := ((231835231537726980483999218351616139734961 : Rat) / 22464554092416489115763640739802201520219059400625)
def q11EdgeS003G005082P06LogP3 : Rat := ((111626974328987066492950884434064349435338017854198409823839209 : Rat) / 106474768331081446674788621088649450346476799895346266450885289218079515625)
def q11EdgeS003G005082P06LogP4 : Rat := ((53747574582151478760031206721172010204971417664834555354993612243111619811325671521 : Rat) / 504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625)
def q11EdgeS003G005082P06LogP5 : Rat := ((25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849 : Rat) / 2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625)
def q11EdgeS003G005082P06LogP6 : Rat := ((12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681 : Rat) / 11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625)
theorem q11EdgeS003G005082P06LogH6_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 6 0 = q11EdgeS003G005082P06LogH6 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P06LogH5_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 5 1 = q11EdgeS003G005082P06LogH5 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4739678690841446597623225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH6)) = q11EdgeS003G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 5 0 q11EdgeS003G005082P06LogH6 q11EdgeS003G005082P06LogH5 q11EdgeS003G005082P06LogH6_exact hBridge32
theorem q11EdgeS003G005082P06LogH4_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 4 2 = q11EdgeS003G005082P06LogH4 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH4 = N3.frac (52140799033662310792942196) (469228190393303213164699275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52136465599255912573855475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (1 : Int) * (52136465599255912573855475 : Int) = (481492711822024342969 : Int) * 4739678690841446597623225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH5) = N3.frac (481492711822024342969) (52136465599255912573855475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52136465599255912573855475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (469228190393303213164699275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52136465599255912573855475 + (481492711822024342969 : Int) * 9) * (469228190393303213164699275 : Int) = (52140799033662310792942196 : Int) * 9 * 52136465599255912573855475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH5)) = N3.frac (52140799033662310792942196) (469228190393303213164699275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (469228190393303213164699275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (469228190393303213164699275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52140799033662310792942196 : Int) * 469228190393303213164699275 = (52140799033662310792942196 : Int) * 469228190393303213164699275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH5)) = q11EdgeS003G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 4 1 q11EdgeS003G005082P06LogH5 q11EdgeS003G005082P06LogH4 q11EdgeS003G005082P06LogH5_exact hBridge32
theorem q11EdgeS003G005082P06LogH3_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 3 3 = q11EdgeS003G005082P06LogH3 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH3 = N3.frac (2224166593052295419227048635841749990096171952801343) (15567935986044626957224203032682925653511808164633125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH4 = N3.frac (52140799033662310792942196) (469228190393303213164699275) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469228190393303213164699275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2223990855149232422460600433240417950501686880661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (52140799033662310792942196 : Int) * (2223990855149232422460600433240417950501686880661875 : Int) = (25105414723285252349743228761719942069296019924 : Int) * 4739678690841446597623225 * 469228190393303213164699275 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH4) = N3.frac (25105414723285252349743228761719942069296019924) (2223990855149232422460600433240417950501686880661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2223990855149232422460600433240417950501686880661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15567935986044626957224203032682925653511808164633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2223990855149232422460600433240417950501686880661875 + (25105414723285252349743228761719942069296019924 : Int) * 7) * (15567935986044626957224203032682925653511808164633125 : Int) = (2224166593052295419227048635841749990096171952801343 : Int) * 7 * 2223990855149232422460600433240417950501686880661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH4)) = N3.frac (2224166593052295419227048635841749990096171952801343) (15567935986044626957224203032682925653511808164633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15567935986044626957224203032682925653511808164633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15567935986044626957224203032682925653511808164633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2224166593052295419227048635841749990096171952801343 : Int) * 15567935986044626957224203032682925653511808164633125 = (2224166593052295419227048635841749990096171952801343 : Int) * 15567935986044626957224203032682925653511808164633125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH4)) = q11EdgeS003G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 3 2 q11EdgeS003G005082P06LogH4 q11EdgeS003G005082P06LogH3 q11EdgeS003G005082P06LogH4_exact hBridge32
theorem q11EdgeS003G005082P06LogH2_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 2 4 = q11EdgeS003G005082P06LogH2 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH2 = N3.frac (14758473810692321211694186808401261517056110916759136980784835528284376672992) (73787014453439442545628514414434069090108422327474962650463505428129104328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH3 = N3.frac (2224166593052295419227048635841749990096171952801343) (15567935986044626957224203032682925653511808164633125) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15567935986044626957224203032682925653511808164633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (2224166593052295419227048635841749990096171952801343 : Int) * (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) = (1070920004432702568483925514447699034426451264144450692134442658555807367 : Int) * 4739678690841446597623225 * 15567935986044626957224203032682925653511808164633125 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH3) = N3.frac (1070920004432702568483925514447699034426451264144450692134442658555807367) (73787014453439442545628514414434069090108422327474962650463505428129104328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73787014453439442545628514414434069090108422327474962650463505428129104328125 + (1070920004432702568483925514447699034426451264144450692134442658555807367 : Int) * 5) * (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) = (14758473810692321211694186808401261517056110916759136980784835528284376672992 : Int) * 5 * 73787014453439442545628514414434069090108422327474962650463505428129104328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH3)) = N3.frac (14758473810692321211694186808401261517056110916759136980784835528284376672992) (73787014453439442545628514414434069090108422327474962650463505428129104328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14758473810692321211694186808401261517056110916759136980784835528284376672992 : Int) * 73787014453439442545628514414434069090108422327474962650463505428129104328125 = (14758473810692321211694186808401261517056110916759136980784835528284376672992 : Int) * 73787014453439442545628514414434069090108422327474962650463505428129104328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH3)) = q11EdgeS003G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 2 3 q11EdgeS003G005082P06LogH3 q11EdgeS003G005082P06LogH2 q11EdgeS003G005082P06LogH3_exact hBridge32
theorem q11EdgeS003G005082P06LogH1_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 1 5 = q11EdgeS003G005082P06LogH1 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH1 = N3.frac (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623) (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH2 = N3.frac (14758473810692321211694186808401261517056110916759136980784835528284376672992) (73787014453439442545628514414434069090108422327474962650463505428129104328125) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73787014453439442545628514414434069090108422327474962650463505428129104328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (14758473810692321211694186808401261517056110916759136980784835528284376672992 : Int) * (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) = (7106097577464571264560987940373976854200113672295845962353763193659886506320771311715958967393248 : Int) * 4739678690841446597623225 * 73787014453439442545628514414434069090108422327474962650463505428129104328125 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH2) = N3.frac (7106097577464571264560987940373976854200113672295845962353763193659886506320771311715958967393248) (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 + (7106097577464571264560987940373976854200113672295845962353763193659886506320771311715958967393248 : Int) * 3) * (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) = (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623 : Int) * 3 * 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH2)) = N3.frac (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623) (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623 : Int) * 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 = (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623 : Int) * 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH2)) = q11EdgeS003G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 1 4 q11EdgeS003G005082P06LogH2 q11EdgeS003G005082P06LogH1 q11EdgeS003G005082P06LogH2_exact hBridge32
theorem q11EdgeS003G005082P06LogH0_exact : hsum (q11EdgeS003G005082P06LogY ^ 2) 0 6 = q11EdgeS003G005082P06LogH0 := by
  have hBridge1 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt2 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge6 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge8 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P06LogH0 = N3.frac (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812) (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P06LogH1 = N3.frac (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623) (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125) := rfl
  have hInt19 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (481492711822024342969 : Int) * (116582686119503049671136950449537678289209168482913486852670101673319674241781724518063220520807627623 : Int) * (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) = (56133713691175399317869039346928688632616683764390634647932766376267286351633384704159163862827173554697804043040190232687 : Int) * 4739678690841446597623225 * 349726740065776755299617168384791912937064905107723573020123243730378043065826211240254513685520703125 := rfl
  have hBridge23 : ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH1) = N3.frac (56133713691175399317869039346928688632616683764390634647932766376267286351633384704159163862827173554697804043040190232687) (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 + (56133713691175399317869039346928688632616683764390634647932766376267286351633384704159163862827173554697804043040190232687 : Int) * 1) * (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) = (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812 : Int) * 1 * 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH1)) = N3.frac (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812) (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812 : Int) * 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 = (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812 : Int) * 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P06LogY ^ 2) * q11EdgeS003G005082P06LogH1)) = q11EdgeS003G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 0 5 q11EdgeS003G005082P06LogH1 q11EdgeS003G005082P06LogH0 q11EdgeS003G005082P06LogH1_exact hBridge32
theorem q11EdgeS003G005082P06LogP0_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P06LogP0 := by
  have hBridge1 : q11EdgeS003G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P06LogP1_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P06LogP1 := by
  have hBridge1 : q11EdgeS003G005082P06LogP1 = N3.frac (481492711822024342969) (4739678690841446597623225) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (481492711822024342969 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 1 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP0 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (481492711822024342969 : Int) * 4739678690841446597623225 = (481492711822024342969 : Int) * 4739678690841446597623225 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP0 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 0 q11EdgeS003G005082P06LogP0 q11EdgeS003G005082P06LogP1 q11EdgeS003G005082P06LogP0_exact hBridge19
theorem q11EdgeS003G005082P06LogP2_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P06LogP2 := by
  have hBridge1 : q11EdgeS003G005082P06LogP2 = N3.frac (231835231537726980483999218351616139734961) (22464554092416489115763640739802201520219059400625) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP1 = N3.frac (481492711822024342969) (4739678690841446597623225) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22464554092416489115763640739802201520219059400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481492711822024342969 : Int) * (481492711822024342969 : Int) * (22464554092416489115763640739802201520219059400625 : Int) = (231835231537726980483999218351616139734961 : Int) * 4739678690841446597623225 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP1 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (231835231537726980483999218351616139734961) (22464554092416489115763640739802201520219059400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22464554092416489115763640739802201520219059400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22464554092416489115763640739802201520219059400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231835231537726980483999218351616139734961 : Int) * 22464554092416489115763640739802201520219059400625 = (231835231537726980483999218351616139734961 : Int) * 22464554092416489115763640739802201520219059400625 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP1 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 1 q11EdgeS003G005082P06LogP1 q11EdgeS003G005082P06LogP2 q11EdgeS003G005082P06LogP1_exact hBridge19
theorem q11EdgeS003G005082P06LogP3_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P06LogP3 := by
  have hBridge1 : q11EdgeS003G005082P06LogP3 = N3.frac (111626974328987066492950884434064349435338017854198409823839209) (106474768331081446674788621088649450346476799895346266450885289218079515625) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP2 = N3.frac (231835231537726980483999218351616139734961) (22464554092416489115763640739802201520219059400625) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (22464554092416489115763640739802201520219059400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106474768331081446674788621088649450346476799895346266450885289218079515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231835231537726980483999218351616139734961 : Int) * (481492711822024342969 : Int) * (106474768331081446674788621088649450346476799895346266450885289218079515625 : Int) = (111626974328987066492950884434064349435338017854198409823839209 : Int) * 22464554092416489115763640739802201520219059400625 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP2 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (111626974328987066492950884434064349435338017854198409823839209) (106474768331081446674788621088649450346476799895346266450885289218079515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106474768331081446674788621088649450346476799895346266450885289218079515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106474768331081446674788621088649450346476799895346266450885289218079515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111626974328987066492950884434064349435338017854198409823839209 : Int) * 106474768331081446674788621088649450346476799895346266450885289218079515625 = (111626974328987066492950884434064349435338017854198409823839209 : Int) * 106474768331081446674788621088649450346476799895346266450885289218079515625 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP2 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 2 q11EdgeS003G005082P06LogP2 q11EdgeS003G005082P06LogP3 q11EdgeS003G005082P06LogP2_exact hBridge19
theorem q11EdgeS003G005082P06LogP4_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P06LogP4 := by
  have hBridge1 : q11EdgeS003G005082P06LogP4 = N3.frac (53747574582151478760031206721172010204971417664834555354993612243111619811325671521) (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP3 = N3.frac (111626974328987066492950884434064349435338017854198409823839209) (106474768331081446674788621088649450346476799895346266450885289218079515625) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (106474768331081446674788621088649450346476799895346266450885289218079515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111626974328987066492950884434064349435338017854198409823839209 : Int) * (481492711822024342969 : Int) * (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 : Int) = (53747574582151478760031206721172010204971417664834555354993612243111619811325671521 : Int) * 106474768331081446674788621088649450346476799895346266450885289218079515625 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP3 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (53747574582151478760031206721172010204971417664834555354993612243111619811325671521) (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53747574582151478760031206721172010204971417664834555354993612243111619811325671521 : Int) * 504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 = (53747574582151478760031206721172010204971417664834555354993612243111619811325671521 : Int) * 504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP3 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 3 q11EdgeS003G005082P06LogP3 q11EdgeS003G005082P06LogP4 q11EdgeS003G005082P06LogP3_exact hBridge19
theorem q11EdgeS003G005082P06LogP5_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P06LogP5 := by
  have hBridge1 : q11EdgeS003G005082P06LogP5 = N3.frac (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849) (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP4 = N3.frac (53747574582151478760031206721172010204971417664834555354993612243111619811325671521) (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53747574582151478760031206721172010204971417664834555354993612243111619811325671521 : Int) * (481492711822024342969 : Int) * (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 : Int) = (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849 : Int) * 504656190571106429003776577755832486200670858741303857171895012597948114092101314921002184250390625 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP4 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849) (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849 : Int) * 2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 = (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849 : Int) * 2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP4 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 4 q11EdgeS003G005082P06LogP4 q11EdgeS003G005082P06LogP5 q11EdgeS003G005082P06LogP4_exact hBridge19
theorem q11EdgeS003G005082P06LogP6_exact : (q11EdgeS003G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P06LogP6 := by
  have hBridge1 : q11EdgeS003G005082P06LogP6 = N3.frac (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681) (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625) := rfl
  have hBridge2 : q11EdgeS003G005082P06LogP5 = N3.frac (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849) (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625) := rfl
  have hBridge3 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hInt4 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge8 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge10 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge9.trans hBridge8
  have hInt11 : (2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25879065439416622402896738210924943813818992039329072047715547368394489555892289656076092307932739885849 : Int) * (481492711822024342969 : Int) * (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 : Int) = (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681 : Int) * 2391908192651093305796753120689174963771868532967640769069785388027090412865791138663775695559582523246981023606402822265625 * 4739678690841446597623225 := rfl
  have hBridge15 : (q11EdgeS003G005082P06LogP5 * (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681) (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681 : Int) * 11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 = (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681 : Int) * 11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 := rfl
  have hBridge19 : (q11EdgeS003G005082P06LogP5 * (q11EdgeS003G005082P06LogY ^ 2)) = q11EdgeS003G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06LogY ^ 2) 5 q11EdgeS003G005082P06LogP5 q11EdgeS003G005082P06LogP6 q11EdgeS003G005082P06LogP5_exact hBridge19
def q11EdgeS003G005082P06LogPositive : QI := ⟨((184989631899 : Rat) / 274877906944), ((369979263799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P06LogPositive_exact : logPos q11EdgeS003G005082P06LogArgument q11EdgeS003G005082P06LogK = q11EdgeS003G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P06LogArgument q11EdgeS003G005082P06LogK q11EdgeS003G005082P06LogDown q11EdgeS003G005082P06LogUp q11EdgeS003G005082P06LogY q11EdgeS003G005082P06LogH0 q11EdgeS003G005082P06LogP6 q11EdgeS003G005082P06LogPositive
    q11EdgeS003G005082P06LogDown_exact q11EdgeS003G005082P06LogUp_exact q11EdgeS003G005082P06LogY_exact q11EdgeS003G005082P06LogH0_exact q11EdgeS003G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06LogDown = N3.frac (1077568685589) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P06LogUp = N3.frac (538784342795) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G005082P06LogY = N3.frac (-21942942187) (2177080313365) := rfl
  have hBridge7 : q11EdgeS003G005082P06LogH0 = N3.frac (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812) (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125) := rfl
  have hBridge8 : q11EdgeS003G005082P06LogP6 = N3.frac (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681) (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1077568685589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077568685588 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2177080313365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177080313364 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21942942187 : Int) * 1 < (0 : Int) * 2177080313365 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21942942186 rfl
  have hBridge16 : q11EdgeS003G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082P06LogY) = N3.frac (21942942187) (2177080313365) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21942942187) (2177080313365))
  have hInt18 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21942942187 : Int) * (1657648511220898836316467781676945178582537510030339443600009206669149923402344892478700716186653515783712547163280196020310812 : Int) * (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) = (-36373685448086803951467828569385345964405011190354671026900749174608891605653132315894860944159233197842296418630368190555707625487025844 : Int) * 2177080313365 * 1657592377507207660917149912637598249893904893346575052965361273902773656115993259093996557022790688610157849359237155830078125 := rfl
  have hBridge22 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0) = N3.frac (-36373685448086803951467828569385345964405011190354671026900749174608891605653132315894860944159233197842296418630368190555707625487025844) (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36373685448086803951467828569385345964405011190354671026900749174608891605653132315894860944159233197842296418630368190555707625487025844 : Int) * (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) = (-72747370896173607902935657138770691928810022380709342053801498349217783211306264631789721888318466395684592837260736381111415250974051688 : Int) * 1 * 3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) = N3.frac (-72747370896173607902935657138770691928810022380709342053801498349217783211306264631789721888318466395684592837260736381111415250974051688) (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24681290188533331916791189772038388164133064478767797689083187872866256699256983708644500504450316137475093264707130891021016474375880991404292297718302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21942942187 : Int) * (12460581397844337543722289039633898244627159216631771515192202116861014736638441844083827314701766491392670877948004285745681 : Int) * (24681290188533331916791189772038388164133064478767797689083187872866256699256983708644500504450316137475093264707130891021016474375880991404292297718302001953125 : Int) = (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 2177080313365 * 11336876291157464557219904091178616602029265338833237540928999329216373261142528860085961133083352779323795897213620795136024402674956385234619140625 := rfl
  have hBridge32 : ((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) = N3.frac (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347) (24681290188533331916791189772038388164133064478767797689083187872866256699256983708644500504450316137475093264707130891021016474375880991404292297718302001953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2177080313365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21942942187 : Int) * (-21942942187 : Int) * (4739678690841446597623225 : Int) = (481492711822024342969 : Int) * 2177080313365 * 2177080313365 := rfl
  have hBridge37 : (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) = N3.frac (481492711822024342969) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082P06LogY ^ 2) = (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogY) := pow_two q11EdgeS003G005082P06LogY
  have hBridge39 : (q11EdgeS003G005082P06LogY ^ 2) = N3.frac (481492711822024342969) (4739678690841446597623225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4739678690841446597623225 - (481492711822024342969 : Int) * 1) * (4739678690841446597623225 : Int) = (4739197198129624573280256 : Int) * 1 * 4739678690841446597623225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2)) = N3.frac (4739197198129624573280256) (4739678690841446597623225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24681290188533331916791189772038388164133064478767797689083187872866256699256983708644500504450316137475093264707130891021016474375880991404292297718302001953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4739678690841446597623225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24678782874827213693434967349082616851216927495062480147929017263233395366010166198380799964057237161153241840793483302373326225091559625523865216614400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4739197198129624573280256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 4739678690841446597623225 * (24678782874827213693434967349082616851216927495062480147929017263233395366010166198380799964057237161153241840793483302373326225091559625523865216614400000000000 : Int) = (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 24681290188533331916791189772038388164133064478767797689083187872866256699256983708644500504450316137475093264707130891021016474375880991404292297718302001953125 * (4739197198129624573280256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))) = N3.frac (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347) (24678782874827213693434967349082616851216927495062480147929017263233395366010166198380799964057237161153241840793483302373326225091559625523865216614400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24678782874827213693434967349082616851216927495062480147929017263233395366010166198380799964057237161153241840793483302373326225091559625523865216614400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * (12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 : Int) = (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 1 * 24678782874827213693434967349082616851216927495062480147929017263233395366010166198380799964057237161153241840793483302373326225091559625523865216614400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2)))) = N3.frac (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347) (12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((538784342795 : Int) * 1099511627776 - (1077568685589 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077568685589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1077568685589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1077568685589 : Int) = (1 : Int) * 1099511627776 * (1077568685589 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) / q11EdgeS003G005082P06LogDown) = N3.frac (1) (1077568685589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72747370896173607902935657138770691928810022380709342053801498349217783211306264631789721888318466395684592837260736381111415250974051688 : Int) * 12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 - (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625) * (51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000 : Int) = (-1044739807037704722438850665712590699488213138756856045960266443600628288753361097641239544140827365680683589265541737438573862416201496159455093414130118256779 : Int) * 3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 * 12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) = N3.frac (-1044739807037704722438850665712590699488213138756856045960266443600628288753361097641239544140827365680683589265541737438573862416201496159455093414130118256779) (51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1044739807037704722438850665712590699488213138756856045960266443600628288753361097641239544140827365680683589265541737438573862416201496159455093414130118256779 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000) * (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Int) = (1703023467215387671299764414521911519835086619746601745356577435320197167750169994328003925075918808703688949180327096701099014796207023212878364416175009867178919339521 : Int) * 51825444037137148756213431433073495387555547739631208310650936252790130268621349016599679924520198038421807865666314934983985072692275213600116954890240000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogK : Rat) * L2.lo)) = N3.frac (1703023467215387671299764414521911519835086619746601745356577435320197167750169994328003925075918808703688949180327096701099014796207023212878364416175009867178919339521) (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72747370896173607902935657138770691928810022380709342053801498349217783211306264631789721888318466395684592837260736381111415250974051688 : Int) * 12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 + (273421817229305945147211773179990380827294538060595171225255883243500264280212360106493090748192317267403210190331591234145706367944347 : Int) * 3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625) * (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) = (-5223699035188523612194241844846629866591369510889806670205337471632542898769614027459101493693037059484293473617897263115544081146179486870443632950983137621321 : Int) * 3608711732654827031975637395107744771559998043210468519859320194678686067799673353296585660353408243806206587005122491671897821067431640625 * 12339391437413606846717483674541308425608463747531240073964508631616697683005083099190399982028618580576620920396741651186663112545779812761932608307200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) = N3.frac (-5223699035188523612194241844846629866591369510889806670205337471632542898769614027459101493693037059484293473617897263115544081146179486870443632950983137621321) (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077568685589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5223699035188523612194241844846629866591369510889806670205337471632542898769614027459101493693037059484293473617897263115544081146179486870443632950983137621321 : Int) * 1077568685589 + (1 : Int) * 259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000) * (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) = (-5223699034948049641809656499157462601532578425272698384184869773012292806055920007356112915064902439174099790855665767699196469045062070085170945130183137621321 : Int) * 259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 * 1077568685589 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) / q11EdgeS003G005082P06LogDown)) = N3.frac (-5223699034948049641809656499157462601532578425272698384184869773012292806055920007356112915064902439174099790855665767699196469045062070085170945130183137621321) (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5223699034948049641809656499157462601532578425272698384184869773012292806055920007356112915064902439174099790855665767699196469045062070085170945130183137621321 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000) * (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Int) = (1703023467217736049919332032193700354207054924684853203584646187114035104071108863098648802585511983843457665538673228631624228491170665648298525034377439845016561768959 : Int) * 259127220185685743781067157165367476937777738698156041553254681263950651343106745082998399622600990192109039328331574674919925363461376068000584774451200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) / q11EdgeS003G005082P06LogDown)) + ((q11EdgeS003G005082P06LogK : Rat) * L2.hi)) = N3.frac (1703023467217736049919332032193700354207054924684853203584646187114035104071108863098648802585511983843457665538673228631624228491170665648298525034377439845016561768959) (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (739958527596 : Int) * 2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 ≤ (1703023467215387671299764414521911519835086619746601745356577435320197167750169994328003925075918808703688949180327096701099014796207023212878364416175009867178919339521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2111699287887499313349132766911434384899348548618898722069974523558767009300105210552442463515586726331410451021022631755862404903582421518310856706755160029341518135296 rfl
  have hInt115 : (1703023467215387671299764414521911519835086619746601745356577435320197167750169994328003925075918808703688949180327096701099014796207023212878364416175009867178919339521 : Int) * 1099511627776 < ((739958527596 : Int)+1) * 2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418839971738338028262851189781607382071137180855281371223528223159501070222421596898713782798876068513404386169715402178902491223970079145757353981244839970658481864703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogK : Rat) * L2.lo))) = N3.frac (739958527596) 1099511627776 := root129_rdn_cert (739958527596 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((739958527598 : Int)-1) * 2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 < (1703023467217736049919332032193700354207054924684853203584646187114035104071108863098648802585511983843457665538673228631624228491170665648298525034377439845016561768959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163229626896809123344113404282922245665262822694260566459741107416627284377379678910211270668481566813790055995311650180819536082879680661366886029680992266960119005183 rfl
  have hInt119 : (1703023467217736049919332032193700354207054924684853203584646187114035104071108863098648802585511983843457665538673228631624228491170665648298525034377439845016561768959 : Int) * 1099511627776 ≤ (739958527598 : Int) * 2530539259625837341611983956693041766970485729474180093293502746718268079522526807451156246314462794844814837190738033934764896127552500664068210688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367309632729028218267870552410119521305222906779919526833761639301640795145147128540944975645981228031024781195426383753945360044672820002701324658319007733039880994816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) / q11EdgeS003G005082P06LogDown)) + ((q11EdgeS003G005082P06LogK : Rat) * L2.hi))) = N3.frac (739958527598) 1099511627776 := root129_rup_cert (739958527598 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082P06LogPositive.lo = N3.frac (184989631899) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G005082P06LogPositive.hi = N3.frac (369979263799) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (739958527596 : Int) * 274877906944 = (184989631899 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogK : Rat) * L2.lo))) = q11EdgeS003G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (739958527598 : Int) * 549755813888 = (369979263799 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082P06LogY * q11EdgeS003G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P06LogY) * q11EdgeS003G005082P06LogP6) / ((1 : Rat) - (q11EdgeS003G005082P06LogY ^ 2))))) + ((q11EdgeS003G005082P06LogUp - q11EdgeS003G005082P06LogDown) / q11EdgeS003G005082P06LogDown)) + ((q11EdgeS003G005082P06LogK : Rat) * L2.hi))) = q11EdgeS003G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082P06LogValue : QI := ⟨((184989631899 : Rat) / 274877906944), ((369979263799 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P06LogValue_exact : logI q11EdgeS003G005082P06LogArgument = q11EdgeS003G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P06LogArgument q11EdgeS003G005082P06LogK q11EdgeS003G005082P06LogPositive q11EdgeS003G005082P06LogValue q11EdgeS003G005082P06LogK_exact q11EdgeS003G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06LogArgument = N3.frac (4992010392636138131707448536137330719121) (2546832302238645700942492969128025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2546832302238645700942492969128025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546832302238645700942492969128024999999 rfl
  have hInt7 : (0 : Int) * 2546832302238645700942492969128025000000 < (4992010392636138131707448536137330719121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4992010392636138131707448536137330719120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P06LogPositive.lo = N3.frac (184989631899) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G005082P06LogPositive.hi = N3.frac (369979263799) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082P06LogValue.lo = N3.frac (184989631899) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G005082P06LogValue.hi = N3.frac (369979263799) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (184989631899 : Int) * 274877906944 = (184989631899 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G005082P06LogPositive.lo = q11EdgeS003G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369979263799 : Int) * 549755813888 = (369979263799 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082P06LogPositive.hi = q11EdgeS003G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P06AtanMagnitude : Rat := ((23261278065627720163 : Rat) / 3685208835000000000)
def q11EdgeS003G005082P06AtanReduced : Rat := ((3685208835000000000 : Rat) / 23261278065627720163)
def q11EdgeS003G005082P06AtanRatio : Rat := ((-8520442725627720163 : Rat) / 96730321097510880652)
def q11EdgeS003G005082P06AtanDown : Rat := ((-96849940581 : Rat) / 1099511627776)
def q11EdgeS003G005082P06AtanUp : Rat := ((-24212485145 : Rat) / 274877906944)
def q11EdgeS003G005082P06AtanIndex : Nat := 1
theorem q11EdgeS003G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P06AtanArgument = q11EdgeS003G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P06AtanArgument = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt5 : (0 : Int) * 3685208835000000000 ≤ (23261278065627720163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23261278065627720163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P06AtanMagnitude = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hInt8 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23261278065627720163 : Int) * 3685208835000000000 = (23261278065627720163 : Int) * 3685208835000000000 := rfl
  have hBridge11 : q11EdgeS003G005082P06AtanArgument = q11EdgeS003G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P06AtanMagnitude = q11EdgeS003G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P06AtanMagnitude = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt5 : (1 : Int) * 3685208835000000000 < (23261278065627720163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19576069230627720162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3685208835000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3685208835000000000 * (23261278065627720163 : Int) = (3685208835000000000 : Int) * 1 * (23261278065627720163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P06AtanMagnitude) = N3.frac (3685208835000000000) (23261278065627720163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P06AtanReduced = N3.frac (3685208835000000000) (23261278065627720163) := rfl
  have hInt14 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3685208835000000000 : Int) * 23261278065627720163 = (3685208835000000000 : Int) * 23261278065627720163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P06AtanMagnitude) = q11EdgeS003G005082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P06AtanIndex_exact : atIdx q11EdgeS003G005082P06AtanReduced = q11EdgeS003G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P06AtanReduced = N3.frac (3685208835000000000) (23261278065627720163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (23261278065627720163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23261278065627720162 rfl
  have hInt12 : (1 : Int) * 23261278065627720163 ≤ (3685208835000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6220392614372279837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G005082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (23261278065627720163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23261278065627720162 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3685208835000000000 : Int) * 8 < (3 : Int) * 23261278065627720163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40302163516883160488 rfl
  have hBridge25 : q11EdgeS003G005082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G005082P06AtanIndex]
theorem q11EdgeS003G005082P06AtanRatio_exact : (q11EdgeS003G005082P06AtanReduced - (q11EdgeS003G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P06AtanReduced * ((q11EdgeS003G005082P06AtanIndex : Rat) / 4)) = q11EdgeS003G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P06AtanReduced = N3.frac (3685208835000000000) (23261278065627720163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G005082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G005082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G005082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93045112262510880652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3685208835000000000 : Int) * 4 - (1 : Int) * 23261278065627720163) * (93045112262510880652 : Int) = (-8520442725627720163 : Int) * 23261278065627720163 * 4 := rfl
  have hBridge16 : (q11EdgeS003G005082P06AtanReduced - ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8520442725627720163) (93045112262510880652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3685208835000000000 : Int) * (1 : Int) * (23261278065627720163 : Int) = (921302208750000000 : Int) * 23261278065627720163 * 4 := rfl
  have hBridge22 : (q11EdgeS003G005082P06AtanReduced * ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (921302208750000000) (23261278065627720163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 23261278065627720163 + (921302208750000000 : Int) * 1) * (23261278065627720163 : Int) = (24182580274377720163 : Int) * 1 * 23261278065627720163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P06AtanReduced * ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (24182580274377720163) (23261278065627720163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93045112262510880652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23261278065627720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96730321097510880652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24182580274377720163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8520442725627720163 : Int) * 23261278065627720163 * (96730321097510880652 : Int) = (-8520442725627720163 : Int) * 93045112262510880652 * (24182580274377720163 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P06AtanReduced - ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P06AtanReduced * ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8520442725627720163) (96730321097510880652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P06AtanRatio = N3.frac (-8520442725627720163) (96730321097510880652) := rfl
  have hInt35 : (96730321097510880652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (96730321097510880652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8520442725627720163 : Int) * 96730321097510880652 = (-8520442725627720163 : Int) * 96730321097510880652 := rfl
  have hBridge38 : ((q11EdgeS003G005082P06AtanReduced - ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P06AtanReduced * ((q11EdgeS003G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P06AtanDown_exact : rdn q11EdgeS003G005082P06AtanRatio = q11EdgeS003G005082P06AtanDown := by
  have hBridge1 : q11EdgeS003G005082P06AtanRatio = N3.frac (-8520442725627720163) (96730321097510880652) := rfl
  have hInt2 : 0 < (96730321097510880652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96849940581 : Int) * 96730321097510880652 ≤ (-8520442725627720163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47866750339236491324 rfl
  have hInt4 : (-8520442725627720163 : Int) * 1099511627776 < ((-96849940581 : Int)+1) * 96730321097510880652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48863570758274389327 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P06AtanRatio) = N3.frac (-96849940581) 1099511627776 := root129_rdn_cert (-96849940581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96849940581 : Int) * 1099511627776 = (-96849940581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P06AtanRatio) = q11EdgeS003G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P06AtanUp_exact : rup q11EdgeS003G005082P06AtanRatio = q11EdgeS003G005082P06AtanUp := by
  have hBridge1 : q11EdgeS003G005082P06AtanRatio = N3.frac (-8520442725627720163) (96730321097510880652) := rfl
  have hInt2 : 0 < (96730321097510880652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96849940580 : Int)-1) * 96730321097510880652 < (-8520442725627720163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47866750339236491323 rfl
  have hInt4 : (-8520442725627720163 : Int) * 1099511627776 ≤ (-96849940580 : Int) * 96730321097510880652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48863570758274389328 rfl
  have hBridge5 : (rup q11EdgeS003G005082P06AtanRatio) = N3.frac (-96849940580) 1099511627776 := root129_rup_cert (-96849940580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P06AtanUp = N3.frac (-24212485145) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96849940580 : Int) * 274877906944 = (-24212485145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P06AtanRatio) = q11EdgeS003G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P06AtanH0 : Rat := ((991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G005082P06AtanH1 : Rat := ((818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G005082P06AtanH2 : Rat := ((135297763604565460618533353523271524547865451466541399367114364298563855877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G005082P06AtanH3 : Rat := ((15980117170103941781338599120992647771854631508375 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G005082P06AtanH4 : Rat := ((13213764816846031846209887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P06AtanP1 : Rat := ((9379910990543230617561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G005082P06AtanP2 : Rat := ((87982730190513689779824921294635705441588721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G005082P06AtanP3 : Rat := ((825270177891999065367326050410357547631304021071498919121802129481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G005082P06AtanP4 : Rat := ((7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G005082P06AtanP5 : Rat := ((72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G005082P06AtanP6 : Rat := ((681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G005082P06AtanH6_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 6 0 = q11EdgeS003G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P06AtanH5_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 5 1 = q11EdgeS003G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9379910990543230617561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH6)) = q11EdgeS003G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 5 0 q11EdgeS003G005082P06AtanH6 q11EdgeS003G005082P06AtanH5 q11EdgeS003G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_85401f085bd9f1a5 : q11EdgeS003G005082P06AtanH4 = N3.frac (13213764816846031846209887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanH4_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 4 2 = q11EdgeS003G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH4 = N3.frac (13213764816846031846209887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85401f085bd9f1a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9379910990543230617561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9379910990543230617561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH5) = N3.frac (-9379910990543230617561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9379910990543230617561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13213764816846031846209887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH5)) = N3.frac (13213764816846031846209887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13213764816846031846209887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13213764816846031846209887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH5)) = q11EdgeS003G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 4 1 q11EdgeS003G005082P06AtanH5 q11EdgeS003G005082P06AtanH4 q11EdgeS003G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3fb58ace8f2df378 : q11EdgeS003G005082P06AtanH3 = N3.frac (15980117170103941781338599120992647771854631508375) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanH3_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 3 3 = q11EdgeS003G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH3 = N3.frac (15980117170103941781338599120992647771854631508375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fb58ace8f2df378
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH4 = N3.frac (13213764816846031846209887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85401f085bd9f1a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9379910990543230617561 : Int) * (13213764816846031846209887 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13771548647998616985990576983780777765803780623 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH4) = N3.frac (-13771548647998616985990576983780777765803780623) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13771548647998616985990576983780777765803780623 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15980117170103941781338599120992647771854631508375 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH4)) = N3.frac (15980117170103941781338599120992647771854631508375) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15980117170103941781338599120992647771854631508375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15980117170103941781338599120992647771854631508375 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH4)) = q11EdgeS003G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 3 2 q11EdgeS003G005082P06AtanH4 q11EdgeS003G005082P06AtanH3 q11EdgeS003G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40515ca3533bd12b : q11EdgeS003G005082P06AtanH2 = N3.frac (135297763604565460618533353523271524547865451466541399367114364298563855877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanH2_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 2 4 = q11EdgeS003G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH2 = N3.frac (135297763604565460618533353523271524547865451466541399367114364298563855877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40515ca3533bd12b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH3 = N3.frac (15980117170103941781338599120992647771854631508375) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fb58ace8f2df378
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9379910990543230617561 : Int) * (15980117170103941781338599120992647771854631508375 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-149892076674026551876110806786640234170161718576252081649862640193573375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH3) = N3.frac (-149892076674026551876110806786640234170161718576252081649862640193573375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-149892076674026551876110806786640234170161718576252081649862640193573375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135297763604565460618533353523271524547865451466541399367114364298563855877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH3)) = N3.frac (135297763604565460618533353523271524547865451466541399367114364298563855877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135297763604565460618533353523271524547865451466541399367114364298563855877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135297763604565460618533353523271524547865451466541399367114364298563855877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH3)) = q11EdgeS003G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 2 3 q11EdgeS003G005082P06AtanH3 q11EdgeS003G005082P06AtanH2 q11EdgeS003G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_813267e9d5d46b64 : q11EdgeS003G005082P06AtanH1 = N3.frac (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanH1_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 1 5 = q11EdgeS003G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH1 = N3.frac (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_813267e9d5d46b64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH2 = N3.frac (135297763604565460618533353523271524547865451466541399367114364298563855877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40515ca3533bd12b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9379910990543230617561 : Int) * (135297763604565460618533353523271524547865451466541399367114364298563855877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1269080979830383465907723484965346092537101054717546209718080427777933423629871162243456109255997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH2) = N3.frac (-1269080979830383465907723484965346092537101054717546209718080427777933423629871162243456109255997) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1269080979830383465907723484965346092537101054717546209718080427777933423629871162243456109255997 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH2)) = N3.frac (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH2)) = q11EdgeS003G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 1 4 q11EdgeS003G005082P06AtanH2 q11EdgeS003G005082P06AtanH1 q11EdgeS003G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21a23c0e009f7634 : q11EdgeS003G005082P06AtanH0 = N3.frac (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanH0_exact : hsum (-q11EdgeS003G005082P06AtanDown ^ 2) 0 6 = q11EdgeS003G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge8 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (-9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P06AtanH0 = N3.frac (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a23c0e009f7634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P06AtanH1 = N3.frac (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_813267e9d5d46b64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9379910990543230617561 : Int) * (818547765890059231324360186420381525844429937943158677800456777728220794154656998272110035142813769 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2559301728518924641339317364795395524744494115813252411471744183696494605576994810133124036413617978559865815521694665803 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH1) = N3.frac (-2559301728518924641339317364795395524744494115813252411471744183696494605576994810133124036413617978559865815521694665803) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2559301728518924641339317364795395524744494115813252411471744183696494605576994810133124036413617978559865815521694665803 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH1)) = N3.frac (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P06AtanDown ^ 2)) * q11EdgeS003G005082P06AtanH1)) = q11EdgeS003G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P06AtanDown ^ 2) 0 5 q11EdgeS003G005082P06AtanH1 q11EdgeS003G005082P06AtanH0 q11EdgeS003G005082P06AtanH1_exact hBridge33
theorem q11EdgeS003G005082P06AtanP0_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e9bc4f55dc432edd : q11EdgeS003G005082P06AtanP1 = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP1_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP1 = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9bc4f55dc432edd
  have hBridge2 : q11EdgeS003G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP0 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9379910990543230617561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9379910990543230617561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP0 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 0 q11EdgeS003G005082P06AtanP0 q11EdgeS003G005082P06AtanP1 q11EdgeS003G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b15035f146e4e23 : q11EdgeS003G005082P06AtanP2 = N3.frac (87982730190513689779824921294635705441588721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP2_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP2 = N3.frac (87982730190513689779824921294635705441588721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b15035f146e4e23
  have hBridge2 : q11EdgeS003G005082P06AtanP1 = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9bc4f55dc432edd
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9379910990543230617561 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (87982730190513689779824921294635705441588721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP1 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (87982730190513689779824921294635705441588721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87982730190513689779824921294635705441588721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (87982730190513689779824921294635705441588721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP1 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 1 q11EdgeS003G005082P06AtanP1 q11EdgeS003G005082P06AtanP2 q11EdgeS003G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ff915ac76ea6f69 : q11EdgeS003G005082P06AtanP3 = N3.frac (825270177891999065367326050410357547631304021071498919121802129481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP3_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP3 = N3.frac (825270177891999065367326050410357547631304021071498919121802129481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff915ac76ea6f69
  have hBridge2 : q11EdgeS003G005082P06AtanP2 = N3.frac (87982730190513689779824921294635705441588721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b15035f146e4e23
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87982730190513689779824921294635705441588721 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (825270177891999065367326050410357547631304021071498919121802129481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP2 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (825270177891999065367326050410357547631304021071498919121802129481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (825270177891999065367326050410357547631304021071498919121802129481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (825270177891999065367326050410357547631304021071498919121802129481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP2 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 2 q11EdgeS003G005082P06AtanP2 q11EdgeS003G005082P06AtanP3 q11EdgeS003G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b07a78a8847db943 : q11EdgeS003G005082P06AtanP4 = N3.frac (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP4_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP4 = N3.frac (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b07a78a8847db943
  have hBridge2 : q11EdgeS003G005082P06AtanP3 = N3.frac (825270177891999065367326050410357547631304021071498919121802129481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ff915ac76ea6f69
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (825270177891999065367326050410357547631304021071498919121802129481 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP3 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP3 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 3 q11EdgeS003G005082P06AtanP3 q11EdgeS003G005082P06AtanP4 q11EdgeS003G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fc9548b06d308d90 : q11EdgeS003G005082P06AtanP5 = N3.frac (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP5_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP5 = N3.frac (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc9548b06d308d90
  have hBridge2 : q11EdgeS003G005082P06AtanP4 = N3.frac (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b07a78a8847db943
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7740960811776729094699656988597734108531978603350315043346125857694715458767208514415841 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP4 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP4 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 4 q11EdgeS003G005082P06AtanP4 q11EdgeS003G005082P06AtanP5 q11EdgeS003G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bcd739d9fb89dacb : q11EdgeS003G005082P06AtanP6 = N3.frac (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanP6_exact : (q11EdgeS003G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P06AtanP6 = N3.frac (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bcd739d9fb89dacb
  have hBridge2 : q11EdgeS003G005082P06AtanP5 = N3.frac (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc9548b06d308d90
  have hBridge3 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-96849940581 : Int) * (-96849940581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9379910990543230617561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P06AtanDown ^ 2) = (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanDown) := pow_two q11EdgeS003G005082P06AtanDown
  have hBridge10 : (q11EdgeS003G005082P06AtanDown ^ 2) = N3.frac (9379910990543230617561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72609523395748989583923035764340481971447775503193571430859882211134662030165762078463004539014764677591183801 : Int) * (9379910990543230617561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P06AtanP5 * (q11EdgeS003G005082P06AtanDown ^ 2)) = N3.frac (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P06AtanP5 * (q11EdgeS003G005082P06AtanDown ^ 2)) = q11EdgeS003G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P06AtanDown ^ 2) 5 q11EdgeS003G005082P06AtanP5 q11EdgeS003G005082P06AtanP6 q11EdgeS003G005082P06AtanP5_exact hBridge19
def q11EdgeS003G005082P06AtanSeries : QI := ⟨((-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181 : Rat) / (5005 * 2 ^ 520)), ((-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G005082P06AtanShifted : QI := ⟨((257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G005082P06AtanPositive : QI := ⟨((2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G005082P06AtanValue : QI := ⟨((1554352555375 : Rat) / 1099511627776), ((1554352555377 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3ec063630c4b7501 : q11EdgeS003G005082P06AtanSeries.lo = N3.frac (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3c9451961b8bf1a : q11EdgeS003G005082P06AtanSeries.hi = N3.frac (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanSeries_exact : atser q11EdgeS003G005082P06AtanRatio = q11EdgeS003G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P06AtanRatio q11EdgeS003G005082P06AtanDown q11EdgeS003G005082P06AtanUp q11EdgeS003G005082P06AtanH0 q11EdgeS003G005082P06AtanP6 q11EdgeS003G005082P06AtanSeries
    q11EdgeS003G005082P06AtanDown_exact q11EdgeS003G005082P06AtanUp_exact q11EdgeS003G005082P06AtanH0_exact q11EdgeS003G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06AtanDown = N3.frac (-96849940581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P06AtanUp = N3.frac (-24212485145) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P06AtanH0 = N3.frac (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a23c0e009f7634
  have hBridge7 : q11EdgeS003G005082P06AtanP6 = N3.frac (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bcd739d9fb89dacb
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-96849940581 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96849940580 rfl
  have hBridge11 : q11EdgeS003G005082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-96849940581 : Int) * (991606901334940882376189563856364176092192236123437800028332108084452839870906865122280336976439447124262855393986090283957 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-96037069473998554037281669348681175673225838846584472714193324784513727271394037597677831935392817650929348868332948188741736867559017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) = N3.frac (-96037069473998554037281669348681175673225838846584472714193324784513727271394037597677831935392817650929348868332948188741736867559017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G005082P06AtanDown) = N3.frac (96849940581) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-96849940581) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (96849940581 : Int) * (681070866517891782914717811893916604101236425336680122617532165638438696973501943886680343529006127865021888396414820824106289329361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) = N3.frac (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat)) = N3.frac (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-96037069473998554037281669348681175673225838846584472714193324784513727271394037597677831935392817650929348868332948188741736867559017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) - (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat))) = N3.frac (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-96037069473998554037281669348681175673225838846584472714193324784513727271394037597677831935392817650929348868332948188741736867559017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (65961672953708001548678571072308158182574048702490312795311784430939037731494727796912987468124911333712258279457188770242455573977007188698741 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1509322008054104821408331756016933994996805506809152245417551019457825768917547438336426866996371850366408865203062941501363611062350317757641418111147438041611 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) + (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat))) = N3.frac (-1509322008054104821408331756016933994996805506809152245417551019457825768917547438336426866996371850366408865203062941501363611062350317757641418111147438041611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-24212485145 : Int) * 1099511627776 - (-96849940581 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G005082P06AtanUp - q11EdgeS003G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1509322008054104821408331756016933994996805506809152245417551019457825768917547438336426866996371850366408865203062941501363611062350317757641418111147438041611 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) + (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P06AtanUp - q11EdgeS003G005082P06AtanDown)) = N3.frac (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G005082P06AtanSeries.lo = N3.frac (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ec063630c4b7501
  have hBridge53 : q11EdgeS003G005082P06AtanSeries.hi = N3.frac (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c9451961b8bf1a
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) - (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat))) = q11EdgeS003G005082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G005082P06AtanDown * q11EdgeS003G005082P06AtanH0) + (((-q11EdgeS003G005082P06AtanDown) * q11EdgeS003G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P06AtanUp - q11EdgeS003G005082P06AtanDown)) = q11EdgeS003G005082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_424cf331f7667cad : q11EdgeS003G005082P06AtanShifted.lo = N3.frac (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f4a5cc3ff07b4ce : q11EdgeS003G005082P06AtanShifted.hi = N3.frac (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanShifted_exact : atanS q11EdgeS003G005082P06AtanReduced = q11EdgeS003G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P06AtanReduced q11EdgeS003G005082P06AtanRatio q11EdgeS003G005082P06AtanIndex q11EdgeS003G005082P06AtanSeries q11EdgeS003G005082P06AtanShifted
    q11EdgeS003G005082P06AtanIndex_exact q11EdgeS003G005082P06AtanRatio_exact q11EdgeS003G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G005082P06AtanSeries.lo = N3.frac (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ec063630c4b7501
  have hBridge9 : q11EdgeS003G005082P06AtanSeries.hi = N3.frac (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c9451961b8bf1a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1509322008054155611896506111178126477496531184090952827435051936998678158991559261395480117936775473366759321384789899940238793097703404448433380406682736072181 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G005082P06AtanSeries.lo) = N3.frac (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1509322008038480469914000214898869100861690709448880511713512838847775688334622452783633940067669718320576087887408007711100970914758600639366580243189455710731 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G005082P06AtanSeries.hi) = N3.frac (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G005082P06AtanShifted.lo = N3.frac (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424cf331f7667cad
  have hBridge21 : q11EdgeS003G005082P06AtanShifted.hi = N3.frac (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4a5cc3ff07b4ce
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G005082P06AtanSeries.lo) = q11EdgeS003G005082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G005082P06AtanSeries.hi) = q11EdgeS003G005082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G005082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4b1553feee8cc33c : q11EdgeS003G005082P06AtanPositive.lo = N3.frac (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c69374992b45d027 : q11EdgeS003G005082P06AtanPositive.hi = N3.frac (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P06AtanPositive_exact : atanP q11EdgeS003G005082P06AtanMagnitude = q11EdgeS003G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P06AtanMagnitude q11EdgeS003G005082P06AtanReduced q11EdgeS003G005082P06AtanShifted q11EdgeS003G005082P06AtanPositive
    q11EdgeS003G005082P06AtanReduced_exact q11EdgeS003G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06AtanMagnitude = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt7 : (1 : Int) * 3685208835000000000 < (23261278065627720163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19576069230627720162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P06AtanShifted.lo = N3.frac (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_424cf331f7667cad
  have hBridge24 : q11EdgeS003G005082P06AtanShifted.hi = N3.frac (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f4a5cc3ff07b4ce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (257416219509421576508445827032791480110319214807088489606577359582302946989551150427760536526224607358089066367628330315148109902237105918843102252284581102621694552193892837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P06AtanShifted.hi) = N3.frac (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (257416219507926678473695440931239367697072593852434302521046828478394435424251534737045717428513900305185257344830510006768060175611742997744145599315996835603192029573021211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P06AtanShifted.lo) = N3.frac (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P06AtanPositive.lo = N3.frac (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1553feee8cc33c
  have hBridge46 : q11EdgeS003G005082P06AtanPositive.hi = N3.frac (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69374992b45d027
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P06AtanShifted.hi) = q11EdgeS003G005082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P06AtanShifted.lo) = q11EdgeS003G005082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P06AtanValue_exact : atanI q11EdgeS003G005082P06AtanArgument = q11EdgeS003G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P06AtanArgument q11EdgeS003G005082P06AtanMagnitude q11EdgeS003G005082P06AtanPositive q11EdgeS003G005082P06AtanValue
    q11EdgeS003G005082P06AtanMagnitude_exact q11EdgeS003G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06AtanArgument = N3.frac (23261278065627720163) (3685208835000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3685208835000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3685208834999999999 rfl
  have hInt7 : (0 : Int) * 3685208835000000000 ≤ (23261278065627720163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23261278065627720163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P06AtanPositive.lo = N3.frac (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1553feee8cc33c
  have hBridge10 : q11EdgeS003G005082P06AtanPositive.hi = N3.frac (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c69374992b45d027
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1554352555375 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 594797730301474719880953301711984892725020752839249452772168332529868934723171830159958697519854945153406794848874727194422443666375471726887489862663966230328577462766665728 rfl
  have hInt13 : (2316069666986189193488550687174475015104062208963125572380954010047987847919860144306529013218207320584875025409910902397099580704399793570835094634228190468876629862488997403 : Int) * 1099511627776 < ((1554352555375 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1043534268950544286060648141550228482959408591205304474364218997202246030377367784559117983689260085500611990556969088345690793234840167496303438195818721769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P06AtanPositive.lo) = N3.frac (1554352555375) 1099511627776 := root129_rdn_cert (1554352555375 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1554352555377 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 600123511603821566976880976416597400211423415837540747080463849209368791236612367074471839571610174286444806468871343308294631506090865427548979801313864579257458715938258943 rfl
  have hInt17 : (2316069666987684091531492733272287222547016837134090826344906687872119129120841696645904407141420725711374217838754297858749724358054375569634617471702852932011087025402282469 : Int) * 1099511627776 ≤ (1554352555377 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1038208487648197438964720466845615975473005928207013180055923480522746173863927247644604841637504856367573978936972472231818605395124773795641948257168823420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G005082P06AtanPositive.hi) = N3.frac (1554352555377) 1099511627776 := root129_rup_cert (1554352555377 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P06AtanValue.lo = N3.frac (1554352555375) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082P06AtanValue.hi = N3.frac (1554352555377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554352555375 : Int) * 1099511627776 = (1554352555375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P06AtanPositive.lo) = q11EdgeS003G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554352555377 : Int) * 1099511627776 = (1554352555377 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P06AtanPositive.hi) = q11EdgeS003G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P06 : EV := ⟨⟨((-10441783805 : Rat) / 17179869184), ((-668274163517 : Rat) / 1099511627776)⟩, ⟨((184989631899 : Rat) / 549755813888), ((369979263799 : Rat) / 1099511627776)⟩, ⟨((1554352555375 : Rat) / 1099511627776), ((1554352555377 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082P06AtU_exact : edge q11EdgeS003G005082P06U q11EdgeS003G005082Y = q11EdgeS003G005082P06 := by
  refine q11Edge082_exact q11EdgeS003G005082P06U q11EdgeS003G005082Y q11EdgeS003G005082P06LogArgument q11EdgeS003G005082P06AtanArgument q11EdgeS003G005082P06LogValue q11EdgeS003G005082P06AtanValue q11EdgeS003G005082P06
    q11EdgeS003G005082P06LogArgument_exact q11EdgeS003G005082P06AtanArgument_exact q11EdgeS003G005082P06LogValue_exact q11EdgeS003G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P06U = N3.frac (69783834196883160489) (50466150063568805000) := rfl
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
  have hInt18 : (0 : Int) * 50466150063568805000 ≤ (69783834196883160489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69783834196883160489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P06LogValue.lo = N3.frac (184989631899) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G005082P06LogValue.hi = N3.frac (369979263799) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (184989631899 : Int) * (549755813888 : Int) = (184989631899 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) = N3.frac (184989631899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (369979263799 : Int) * (1099511627776 : Int) = (369979263799 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) = N3.frac (369979263799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P06AtanValue.lo = N3.frac (1554352555375) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082P06AtanValue.hi = N3.frac (1554352555377) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((184989631899 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364766181989 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-364766181989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (69783834196883160489 : Int) * (-364766181989 : Int) * (27744059401991211330662563840000 : Int) = (-25454782764550484575500068232621 : Int) * 50466150063568805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-25454782764550484575500068232621) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1554352555375 : Int) * (173400371262445070816641024 : Int) = (53701066591619781919921875 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.lo) = N3.frac (53701066591619781919921875) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25454782764550484575500068232621 : Int) * 173400371262445070816641024 + (53701066591619781919921875 : Int) * 27744059401991211330662563840000) * (27744059401991211330662563840000 : Int) = (-16862612109891319468312568232621 : Int) * 27744059401991211330662563840000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.lo)) = N3.frac (-16862612109891319468312568232621) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((369979263799 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729532363977 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-729532363977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (69783834196883160489 : Int) * (-729532363977 : Int) * (1913383407033876643493969920000 : Int) = (-1755502259621765010924250113957 : Int) * 50466150063568805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1755502259621765010924250113957) (1913383407033876643493969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1554352555377 : Int) * (173400371262445070816641024 : Int) = (53701066591688879585578125 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.hi) = N3.frac (53701066591688879585578125) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1913383407033876643493969920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55488118803982422661325127680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1755502259621765010924250113957 : Int) * 173400371262445070816641024 + (53701066591688879585578125 : Int) * 1913383407033876643493969920000) * (55488118803982422661325127680000 : Int) = (-33725224219690743849418253304753 : Int) * 1913383407033876643493969920000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.hi)) = N3.frac (-33725224219690743849418253304753) (55488118803982422661325127680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27744059401991211330662563840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-668274163520 : Int) * 27744059401991211330662563840000 ≤ (-16862612109891319468312568232621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12973715333280228146415983919104 rfl
  have hInt80 : (-16862612109891319468312568232621 : Int) * 1099511627776 < ((-668274163520 : Int)+1) * 27744059401991211330662563840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14770344068710983184246579920895 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.lo))) = N3.frac (-668274163520) 1099511627776 := root129_rdn_cert (-668274163520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55488118803982422661325127680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-668274163517 : Int)-1) * 55488118803982422661325127680000 < (-33725224219690743849418253304753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16010909978053188030885550620671 rfl
  have hInt84 : (-33725224219690743849418253304753 : Int) * 1099511627776 ≤ (-668274163517 : Int) * 55488118803982422661325127680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39477208825929234630439577059328 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.hi))) = N3.frac (-668274163517) 1099511627776 := root129_rup_cert (-668274163517 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P06.g.lo = N3.frac (-10441783805) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-668274163520 : Int) * 17179869184 = (-10441783805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.lo))) = q11EdgeS003G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P06.g.hi = N3.frac (-668274163517) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-668274163517 : Int) * 1099511627776 = (-668274163517 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P06AtanValue.hi))) = q11EdgeS003G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P06.l.lo = N3.frac (184989631899) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (184989631899 : Int) * 549755813888 = (184989631899 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.lo) = q11EdgeS003G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P06.l.hi = N3.frac (369979263799) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (369979263799 : Int) * 1099511627776 = (369979263799 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P06LogValue.hi) = q11EdgeS003G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P06.a.lo = N3.frac (1554352555375) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1554352555375 : Int) * 1099511627776 = (1554352555375 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082P06AtanValue.lo = q11EdgeS003G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P06.a.hi = N3.frac (1554352555377) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1554352555377 : Int) * 1099511627776 = (1554352555377 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082P06AtanValue.hi = q11EdgeS003G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P06_exact : edge (q11EdgeS003G005082X - pinnedEdge 6) q11EdgeS003G005082Y = q11EdgeS003G005082P06 := by
  rw [q11EdgeS003G005082P06U_exact]
  exact q11EdgeS003G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
