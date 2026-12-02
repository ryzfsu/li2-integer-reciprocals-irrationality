/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082P05U : Rat := ((21986664515570561 : Rat) / 26118426288445000)
def q11EdgeS004G036082P05LogArgument : Rat := ((1188071345862788714310011369854721 : Rat) / 682172191784934858340518025000000)
def q11EdgeS004G036082P05AtanArgument : Rat := ((21986664515570561 : Rat) / 26545393750000000)
theorem q11EdgeS004G036082P05U_exact : q11EdgeS004G036082X - pinnedEdge 5 = q11EdgeS004G036082P05U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (28 : Int) * 3264803286055625) * (26118426288445000 : Int) = (21986664515570561 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 5) = N3.frac (21986664515570561) (26118426288445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P05U = N3.frac (21986664515570561) (26118426288445000) := rfl
  have hInt9 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21986664515570561 : Int) * 26118426288445000 = (21986664515570561 : Int) * 26118426288445000 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 5) = q11EdgeS004G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P05LogArgument_exact : q11EdgeS004G036082P05U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P05LogArgument := by
  have hBridge1 : q11EdgeS004G036082P05U = N3.frac (21986664515570561) (26118426288445000) := rfl
  have hInt2 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21986664515570561 : Int) * (21986664515570561 : Int) * (682172191784934858340518025000000 : Int) = (483413416520249651810011369854721 : Int) * 26118426288445000 * 26118426288445000 := rfl
  have hBridge6 : (q11EdgeS004G036082P05U * q11EdgeS004G036082P05U) = N3.frac (483413416520249651810011369854721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05U ^ 2) = (q11EdgeS004G036082P05U * q11EdgeS004G036082P05U) := pow_two q11EdgeS004G036082P05U
  have hBridge8 : (q11EdgeS004G036082P05U ^ 2) = N3.frac (483413416520249651810011369854721) (682172191784934858340518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((483413416520249651810011369854721 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 682172191784934858340518025000000) * (682172191784934858340518025000000 : Int) = (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P05U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P05LogArgument = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := rfl
  have hInt23 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 = (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P05U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P05AtanArgument_exact : q11EdgeS004G036082P05U / q11EdgeS004G036082Y = q11EdgeS004G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P05U = N3.frac (21986664515570561) (26118426288445000) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21986664515570561 : Int) * 5223685257689 * (26545393750000000 : Int) = (21986664515570561 : Int) * 26118426288445000 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P05U / q11EdgeS004G036082Y) = N3.frac (21986664515570561) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P05AtanArgument = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hInt10 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21986664515570561 : Int) * 26545393750000000 = (21986664515570561 : Int) * 26545393750000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P05U / q11EdgeS004G036082Y) = q11EdgeS004G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P05LogK : Int := 1
def q11EdgeS004G036082P05LogDown : Rat := ((957454932299 : Rat) / 1099511627776)
def q11EdgeS004G036082P05LogUp : Rat := ((239363733075 : Rat) / 274877906944)
def q11EdgeS004G036082P05LogY : Rat := ((-142056695477 : Rat) / 2056966560075)
theorem q11EdgeS004G036082P05LogK_exact : logRed q11EdgeS004G036082P05LogArgument = q11EdgeS004G036082P05LogK := by
  have hBridge1 : q11EdgeS004G036082P05LogArgument = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := rfl
  have hInt2 : (682172191784934858340518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (89268516039155325653755304735681 : Int) * 1188071345862788714310011369854721 + (-155470081118829017901080960284731 : Int) * 682172191784934858340518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P05LogArgument.num = (1188071345862788714310011369854721 : Int) ∧ q11EdgeS004G036082P05LogArgument.den = (682172191784934858340518025000000 : Nat) := N3.canonical hInt2 (89268516039155325653755304735681) (-155470081118829017901080960284731) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1188071345862788714310011369854721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1188071345862788714310011369854721 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1188071345862788714310011369854721 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 109 ≤ 682172191784934858340518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (682172191784934858340518025000000 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 682172191784934858340518025000000 = 109 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1188071345862788714310011369854721 : Int) * 1 * (682172191784934858340518025000000 : Int) = (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P05LogArgument / pow2z (0 : Int)) = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt41 : (4 : Int) * 682172191784934858340518025000000 < (1188071345862788714310011369854721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 835525270448626709567962009564162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 109 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1188071345862788714310011369854721 : Int) - (Nat.log2 682172191784934858340518025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082P05LogArgument (0) he hBridge42
theorem q11EdgeS004G036082P05LogDown_exact : rdn (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK) = q11EdgeS004G036082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogArgument = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1188071345862788714310011369854721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK) = N3.frac (1188071345862788714310011369854721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (957454932299 : Int) * 1364344383569869716681036050000000 ≤ (1188071345862788714310011369854721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207404896671143732103484398330496 rfl
  have hInt18 : (1188071345862788714310011369854721 : Int) * 1099511627776 < ((957454932299 : Int)+1) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156939486898725984577551651669503 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK)) = N3.frac (957454932299) 1099511627776 := root129_rdn_cert (957454932299 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P05LogDown = N3.frac (957454932299) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (957454932299 : Int) * 1099511627776 = (957454932299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK)) = q11EdgeS004G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P05LogUp_exact : rup (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK) = q11EdgeS004G036082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogArgument = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := rfl
  have hInt10 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1188071345862788714310011369854721 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1188071345862788714310011369854721 : Int) * 682172191784934858340518025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK) = N3.frac (1188071345862788714310011369854721) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((957454932300 : Int)-1) * 1364344383569869716681036050000000 < (1188071345862788714310011369854721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207404896671143732103484398330495 rfl
  have hInt18 : (1188071345862788714310011369854721 : Int) * 1099511627776 ≤ (957454932300 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1156939486898725984577551651669504 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK)) = N3.frac (957454932300) 1099511627776 := root129_rup_cert (957454932300 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P05LogUp = N3.frac (239363733075) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (957454932300 : Int) * 274877906944 = (239363733075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P05LogArgument / pow2z q11EdgeS004G036082P05LogK)) = q11EdgeS004G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P05LogY_exact : logCoordinate q11EdgeS004G036082P05LogDown = q11EdgeS004G036082P05LogY := by
  have hBridge1 : q11EdgeS004G036082P05LogDown = N3.frac (957454932299) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((957454932299 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142056695477 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P05LogDown - (1 : Rat)) = N3.frac (-142056695477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((957454932299 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2056966560075 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P05LogDown + (1 : Rat)) = N3.frac (2056966560075) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142056695477 : Int) * 1099511627776 * (2056966560075 : Int) = (-142056695477 : Int) * 1099511627776 * (2056966560075 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P05LogDown - (1 : Rat)) / (q11EdgeS004G036082P05LogDown + (1 : Rat))) = N3.frac (-142056695477) (2056966560075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P05LogDown = ((q11EdgeS004G036082P05LogDown - (1 : Rat)) / (q11EdgeS004G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P05LogDown = N3.frac (-142056695477) (2056966560075) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt23 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142056695477 : Int) * 2056966560075 = (-142056695477 : Int) * 2056966560075 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P05LogDown = q11EdgeS004G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P05LogH0 : Rat := ((553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612 : Rat) / 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625)
def q11EdgeS004G036082P05LogH1 : Rat := ((43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603 : Rat) / 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625)
def q11EdgeS004G036082P05LogH2 : Rat := ((6193053289799474997442020605675548966692919478769475258451105627576955232 : Rat) / 30859743344709273455653270899085096536629649021434886332963053197509765625)
def q11EdgeS004G036082P05LogH3 : Rat := ((1045813247262681077487213231670304797561478676883 : Rat) / 7293531229466354837013069732335676276510012890625)
def q11EdgeS004G036082P05LogH4 : Rat := ((576837613142014449807156 : Rat) / 5171358413548284936006875)
def q11EdgeS004G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P05LogP1 : Rat := ((20180104729845112257529 : Rat) / 4231111429266778584005625)
def q11EdgeS004G036082P05LogP2 : Rat := ((407236626907517071171107892237107762817185841 : Rat) / 17902303926871961872668443888460296315070031640625)
def q11EdgeS004G036082P05LogP3 : Rat := ((8218077780822554558702610802220801908358233348016024700006244446889 : Rat) / 75746642755195489391148937661390691499000047598067448271818403302978515625)
def q11EdgeS004G036082P05LogP4 : Rat := ((165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281 : Rat) / 320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625)
def q11EdgeS004G036082P05LogP5 : Rat := ((3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649 : Rat) / 1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625)
def q11EdgeS004G036082P05LogP6 : Rat := ((67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321 : Rat) / 5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625)
theorem q11EdgeS004G036082P05LogH6_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 6 0 = q11EdgeS004G036082P05LogH6 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P05LogH5_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 5 1 = q11EdgeS004G036082P05LogH5 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4231111429266778584005625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH6)) = q11EdgeS004G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 5 0 q11EdgeS004G036082P05LogH6 q11EdgeS004G036082P05LogH5 q11EdgeS004G036082P05LogH6_exact hBridge32
theorem q11EdgeS004G036082P05LogH4_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 4 2 = q11EdgeS004G036082P05LogH4 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH4 = N3.frac (576837613142014449807156) (5171358413548284936006875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46542225721934564424061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (1 : Int) * (46542225721934564424061875 : Int) = (20180104729845112257529 : Int) * 4231111429266778584005625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH5) = N3.frac (20180104729845112257529) (46542225721934564424061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46542225721934564424061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5171358413548284936006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46542225721934564424061875 + (20180104729845112257529 : Int) * 9) * (5171358413548284936006875 : Int) = (576837613142014449807156 : Int) * 9 * 46542225721934564424061875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH5)) = N3.frac (576837613142014449807156) (5171358413548284936006875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5171358413548284936006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5171358413548284936006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576837613142014449807156 : Int) * 5171358413548284936006875 = (576837613142014449807156 : Int) * 5171358413548284936006875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH5)) = q11EdgeS004G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 4 1 q11EdgeS004G036082P05LogH5 q11EdgeS004G036082P05LogH4 q11EdgeS004G036082P05LogH5_exact hBridge32
theorem q11EdgeS004G036082P05LogH3_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 3 3 = q11EdgeS004G036082P05LogH3 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH3 = N3.frac (1045813247262681077487213231670304797561478676883) (7293531229466354837013069732335676276510012890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH4 = N3.frac (576837613142014449807156) (5171358413548284936006875) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5171358413548284936006875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (576837613142014449807156 : Int) * (7293531229466354837013069732335676276510012890625 : Int) = (3880214481773243628203269908065329488619692508 : Int) * 4231111429266778584005625 * 5171358413548284936006875 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH4) = N3.frac (3880214481773243628203269908065329488619692508) (7293531229466354837013069732335676276510012890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7293531229466354837013069732335676276510012890625 + (3880214481773243628203269908065329488619692508 : Int) * 7) * (7293531229466354837013069732335676276510012890625 : Int) = (1045813247262681077487213231670304797561478676883 : Int) * 7 * 7293531229466354837013069732335676276510012890625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH4)) = N3.frac (1045813247262681077487213231670304797561478676883) (7293531229466354837013069732335676276510012890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1045813247262681077487213231670304797561478676883 : Int) * 7293531229466354837013069732335676276510012890625 = (1045813247262681077487213231670304797561478676883 : Int) * 7293531229466354837013069732335676276510012890625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH4)) = q11EdgeS004G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 3 2 q11EdgeS004G036082P05LogH4 q11EdgeS004G036082P05LogH3 q11EdgeS004G036082P05LogH4_exact hBridge32
theorem q11EdgeS004G036082P05LogH2_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 2 4 = q11EdgeS004G036082P05LogH2 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH2 = N3.frac (6193053289799474997442020605675548966692919478769475258451105627576955232) (30859743344709273455653270899085096536629649021434886332963053197509765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH3 = N3.frac (1045813247262681077487213231670304797561478676883) (7293531229466354837013069732335676276510012890625) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7293531229466354837013069732335676276510012890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (1045813247262681077487213231670304797561478676883 : Int) * (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) = (21104620857620306311366425858529659366989674482497991858494988075002107 : Int) * 4231111429266778584005625 * 7293531229466354837013069732335676276510012890625 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH3) = N3.frac (21104620857620306311366425858529659366989674482497991858494988075002107) (30859743344709273455653270899085096536629649021434886332963053197509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30859743344709273455653270899085096536629649021434886332963053197509765625 + (21104620857620306311366425858529659366989674482497991858494988075002107 : Int) * 5) * (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) = (6193053289799474997442020605675548966692919478769475258451105627576955232 : Int) * 5 * 30859743344709273455653270899085096536629649021434886332963053197509765625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH3)) = N3.frac (6193053289799474997442020605675548966692919478769475258451105627576955232) (30859743344709273455653270899085096536629649021434886332963053197509765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6193053289799474997442020605675548966692919478769475258451105627576955232 : Int) * 30859743344709273455653270899085096536629649021434886332963053197509765625 = (6193053289799474997442020605675548966692919478769475258451105627576955232 : Int) * 30859743344709273455653270899085096536629649021434886332963053197509765625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH3)) = q11EdgeS004G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 2 3 q11EdgeS004G036082P05LogH3 q11EdgeS004G036082P05LogH2 q11EdgeS004G036082P05LogH3_exact hBridge32
theorem q11EdgeS004G036082P05LogH1_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 1 5 = q11EdgeS004G036082P05LogH1 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH1 = N3.frac (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603) (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH2 = N3.frac (6193053289799474997442020605675548966692919478769475258451105627576955232) (30859743344709273455653270899085096536629649021434886332963053197509765625) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30859743344709273455653270899085096536629649021434886332963053197509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (6193053289799474997442020605675548966692919478769475258451105627576955232 : Int) * (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) = (124976463985665218104336817510715807476780646961690339173920343112988551701492089082291687941728 : Int) * 4231111429266778584005625 * 30859743344709273455653270899085096536629649021434886332963053197509765625 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH2) = N3.frac (124976463985665218104336817510715807476780646961690339173920343112988551701492089082291687941728) (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 + (124976463985665218104336817510715807476780646961690339173920343112988551701492089082291687941728 : Int) * 3) * (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) = (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603 : Int) * 3 * 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH2)) = N3.frac (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603) (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603 : Int) * 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 = (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603 : Int) * 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH2)) = q11EdgeS004G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 1 4 q11EdgeS004G036082P05LogH2 q11EdgeS004G036082P05LogH1 q11EdgeS004G036082P05LogH2_exact hBridge32
theorem q11EdgeS004G036082P05LogH0_exact : hsum (q11EdgeS004G036082P05LogY ^ 2) 0 6 = q11EdgeS004G036082P05LogH0 := by
  have hBridge1 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt2 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge6 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge8 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P05LogH0 = N3.frac (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612) (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P05LogH1 = N3.frac (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603) (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625) := rfl
  have hInt19 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20180104729845112257529 : Int) * (43648647387331935962364146511788720363582248551363200042203853749303978807374849722030747498488603 : Int) * (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) = (880834275592438702538425259119828035096531809450163000318963532526434130107719021293579555360377300897702659796807441987 : Int) * 4231111429266778584005625 * 130571012770038812232779429082834013668316403713204529109089800218572970767020072898845367431640625 := rfl
  have hBridge23 : ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH1) = N3.frac (880834275592438702538425259119828035096531809450163000318963532526434130107719021293579555360377300897702659796807441987) (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 + (880834275592438702538425259119828035096531809450163000318963532526434130107719021293579555360377300897702659796807441987 : Int) * 1) * (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) = (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612 : Int) * 1 * 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH1)) = N3.frac (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612) (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612 : Int) * 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 = (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612 : Int) * 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P05LogY ^ 2) * q11EdgeS004G036082P05LogH1)) = q11EdgeS004G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 0 5 q11EdgeS004G036082P05LogH1 q11EdgeS004G036082P05LogH0 q11EdgeS004G036082P05LogH1_exact hBridge32
theorem q11EdgeS004G036082P05LogP0_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P05LogP0 := by
  have hBridge1 : q11EdgeS004G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P05LogP1_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P05LogP1 := by
  have hBridge1 : q11EdgeS004G036082P05LogP1 = N3.frac (20180104729845112257529) (4231111429266778584005625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20180104729845112257529 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 1 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP0 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20180104729845112257529 : Int) * 4231111429266778584005625 = (20180104729845112257529 : Int) * 4231111429266778584005625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP0 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 0 q11EdgeS004G036082P05LogP0 q11EdgeS004G036082P05LogP1 q11EdgeS004G036082P05LogP0_exact hBridge19
theorem q11EdgeS004G036082P05LogP2_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P05LogP2 := by
  have hBridge1 : q11EdgeS004G036082P05LogP2 = N3.frac (407236626907517071171107892237107762817185841) (17902303926871961872668443888460296315070031640625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP1 = N3.frac (20180104729845112257529) (4231111429266778584005625) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17902303926871961872668443888460296315070031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20180104729845112257529 : Int) * (20180104729845112257529 : Int) * (17902303926871961872668443888460296315070031640625 : Int) = (407236626907517071171107892237107762817185841 : Int) * 4231111429266778584005625 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP1 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (407236626907517071171107892237107762817185841) (17902303926871961872668443888460296315070031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17902303926871961872668443888460296315070031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17902303926871961872668443888460296315070031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (407236626907517071171107892237107762817185841 : Int) * 17902303926871961872668443888460296315070031640625 = (407236626907517071171107892237107762817185841 : Int) * 17902303926871961872668443888460296315070031640625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP1 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 1 q11EdgeS004G036082P05LogP1 q11EdgeS004G036082P05LogP2 q11EdgeS004G036082P05LogP1_exact hBridge19
theorem q11EdgeS004G036082P05LogP3_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P05LogP3 := by
  have hBridge1 : q11EdgeS004G036082P05LogP3 = N3.frac (8218077780822554558702610802220801908358233348016024700006244446889) (75746642755195489391148937661390691499000047598067448271818403302978515625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP2 = N3.frac (407236626907517071171107892237107762817185841) (17902303926871961872668443888460296315070031640625) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (17902303926871961872668443888460296315070031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75746642755195489391148937661390691499000047598067448271818403302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (407236626907517071171107892237107762817185841 : Int) * (20180104729845112257529 : Int) * (75746642755195489391148937661390691499000047598067448271818403302978515625 : Int) = (8218077780822554558702610802220801908358233348016024700006244446889 : Int) * 17902303926871961872668443888460296315070031640625 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP2 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (8218077780822554558702610802220801908358233348016024700006244446889) (75746642755195489391148937661390691499000047598067448271818403302978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75746642755195489391148937661390691499000047598067448271818403302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75746642755195489391148937661390691499000047598067448271818403302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8218077780822554558702610802220801908358233348016024700006244446889 : Int) * 75746642755195489391148937661390691499000047598067448271818403302978515625 = (8218077780822554558702610802220801908358233348016024700006244446889 : Int) * 75746642755195489391148937661390691499000047598067448271818403302978515625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP2 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 2 q11EdgeS004G036082P05LogP2 q11EdgeS004G036082P05LogP3 q11EdgeS004G036082P05LogP2_exact hBridge19
theorem q11EdgeS004G036082P05LogP4_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P05LogP4 := by
  have hBridge1 : q11EdgeS004G036082P05LogP4 = N3.frac (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281) (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP3 = N3.frac (8218077780822554558702610802220801908358233348016024700006244446889) (75746642755195489391148937661390691499000047598067448271818403302978515625) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (75746642755195489391148937661390691499000047598067448271818403302978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8218077780822554558702610802220801908358233348016024700006244446889 : Int) * (20180104729845112257529 : Int) * (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 : Int) = (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281 : Int) * 75746642755195489391148937661390691499000047598067448271818403302978515625 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP3 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281) (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281 : Int) * 320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 = (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281 : Int) * 320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP3 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 3 q11EdgeS004G036082P05LogP3 q11EdgeS004G036082P05LogP4 q11EdgeS004G036082P05LogP3_exact hBridge19
theorem q11EdgeS004G036082P05LogP5_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P05LogP5 := by
  have hBridge1 : q11EdgeS004G036082P05LogP5 = N3.frac (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649) (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP4 = N3.frac (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281) (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165841670295012257025834927900208422061443293039881020775172814439685200462988382730877281 : Int) * (20180104729845112257529 : Int) * (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 : Int) = (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649 : Int) * 320492485890095266389549507748774397185867536386956571449584055081951837337231088024438629150390625 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP4 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649) (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649 : Int) * 1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 = (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649 : Int) * 1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP4 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 4 q11EdgeS004G036082P05LogP4 q11EdgeS004G036082P05LogP5 q11EdgeS004G036082P05LogP4_exact hBridge19
theorem q11EdgeS004G036082P05LogP6_exact : (q11EdgeS004G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P05LogP6 := by
  have hBridge1 : q11EdgeS004G036082P05LogP6 = N3.frac (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321) (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625) := rfl
  have hBridge2 : q11EdgeS004G036082P05LogP5 = N3.frac (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649) (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625) := rfl
  have hBridge3 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hInt4 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge8 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge10 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge9.trans hBridge8
  have hInt11 : (1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3346702275125790501495412811656198965321603813637400962271361900963398045900695820790805580766154226000567298649 : Int) * (20180104729845112257529 : Int) * (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 : Int) = (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321 : Int) * 1356039420043703851089824853422802008624265847884711498140041447846403442903252409185168134336271353001732926273345947265625 * 4231111429266778584005625 := rfl
  have hBridge15 : (q11EdgeS004G036082P05LogP5 * (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321) (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321 : Int) * 5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 = (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321 : Int) * 5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 := rfl
  have hBridge19 : (q11EdgeS004G036082P05LogP5 * (q11EdgeS004G036082P05LogY ^ 2)) = q11EdgeS004G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05LogY ^ 2) 5 q11EdgeS004G036082P05LogP5 q11EdgeS004G036082P05LogP6 q11EdgeS004G036082P05LogP5_exact hBridge19
def q11EdgeS004G036082P05LogPositive : QI := ⟨((305006970287 : Rat) / 549755813888), ((610013940577 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082P05LogPositive_exact : logPos q11EdgeS004G036082P05LogArgument q11EdgeS004G036082P05LogK = q11EdgeS004G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P05LogArgument q11EdgeS004G036082P05LogK q11EdgeS004G036082P05LogDown q11EdgeS004G036082P05LogUp q11EdgeS004G036082P05LogY q11EdgeS004G036082P05LogH0 q11EdgeS004G036082P05LogP6 q11EdgeS004G036082P05LogPositive
    q11EdgeS004G036082P05LogDown_exact q11EdgeS004G036082P05LogUp_exact q11EdgeS004G036082P05LogY_exact q11EdgeS004G036082P05LogH0_exact q11EdgeS004G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05LogDown = N3.frac (957454932299) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P05LogUp = N3.frac (239363733075) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P05LogY = N3.frac (-142056695477) (2056966560075) := rfl
  have hBridge7 : q11EdgeS004G036082P05LogH0 = N3.frac (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612) (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625) := rfl
  have hBridge8 : q11EdgeS004G036082P05LogP6 = N3.frac (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321) (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (957454932299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957454932298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2056966560075 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2056966560074 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142056695477 : Int) * 1 < (0 : Int) * 2056966560075 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142056695476 rfl
  have hBridge16 : q11EdgeS004G036082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P05LogY) = N3.frac (142056695477) (2056966560075) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142056695477) (2056966560075))
  have hInt18 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142056695477 : Int) * (553341338737842155813207809986928053770908543910628921501817331173653762720321663504139856507174632227529635585974785957612 : Int) * (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) = (-78605842051917146664450047157831117885242236543929695405332602116616591576195949671893660324658183596005647618429602620980743714120924 : Int) * 2056966560075 * 552460504462249717110669384727808225735812012101178758501498367641127328590213944482846276951814254926631932926177978515625 := rfl
  have hBridge22 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0) = N3.frac (-78605842051917146664450047157831117885242236543929695405332602116616591576195949671893660324658183596005647618429602620980743714120924) (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78605842051917146664450047157831117885242236543929695405332602116616591576195949671893660324658183596005647618429602620980743714120924 : Int) * (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) = (-157211684103834293328900094315662235770484473087859390810665204233233183152391899343787320649316367192011295236859205241961487428241848 : Int) * 1 * 1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) = N3.frac (-157211684103834293328900094315662235770484473087859390810665204233233183152391899343787320649316367192011295236859205241961487428241848) (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11801956485649640546726489518491864847160927001190166165465596752360771384560921088405444260076292103747228968434724207073137080634498221417550742626190185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142056695477 : Int) * (67536802411649363084099858925479940433947963718438684432459500603155206173618529040101236429399113657665199439520163309716949541778321 : Int) * (11801956485649640546726489518491864847160927001190166165465596752360771384560921088405444260076292103747228968434724207073137080634498221417550742626190185546875 : Int) = (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 2056966560075 * 5737553888683209320172540296172303513260810733693018986384795836633295437147711302909740016560143594412744463309976401524431612792074680328369140625 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) = N3.frac (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117) (11801956485649640546726489518491864847160927001190166165465596752360771384560921088405444260076292103747228968434724207073137080634498221417550742626190185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2056966560075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142056695477 : Int) * (-142056695477 : Int) * (4231111429266778584005625 : Int) = (20180104729845112257529 : Int) * 2056966560075 * 2056966560075 := rfl
  have hBridge37 : (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) = N3.frac (20180104729845112257529) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P05LogY ^ 2) = (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogY) := pow_two q11EdgeS004G036082P05LogY
  have hBridge39 : (q11EdgeS004G036082P05LogY ^ 2) = N3.frac (20180104729845112257529) (4231111429266778584005625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4231111429266778584005625 - (20180104729845112257529 : Int) * 1) * (4231111429266778584005625 : Int) = (4210931324536933471748096 : Int) * 1 * 4231111429266778584005625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2)) = N3.frac (4210931324536933471748096) (4231111429266778584005625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (11801956485649640546726489518491864847160927001190166165465596752360771384560921088405444260076292103747228968434724207073137080634498221417550742626190185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4231111429266778584005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (11745667559706899124785840902077376813196396194209187017557050649850357587106899015770418701980414951744692520336220091775176054851271393280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4210931324536933471748096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 4231111429266778584005625 * (11745667559706899124785840902077376813196396194209187017557050649850357587106899015770418701980414951744692520336220091775176054851271393280000000000000000000000 : Int) = (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 11801956485649640546726489518491864847160927001190166165465596752360771384560921088405444260076292103747228968434724207073137080634498221417550742626190185546875 * (4210931324536933471748096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))) = N3.frac (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117) (11745667559706899124785840902077376813196396194209187017557050649850357587106899015770418701980414951744692520336220091775176054851271393280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11745667559706899124785840902077376813196396194209187017557050649850357587106899015770418701980414951744692520336220091775176054851271393280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * (5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 : Int) = (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 1 * 11745667559706899124785840902077376813196396194209187017557050649850357587106899015770418701980414951744692520336220091775176054851271393280000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2)))) = N3.frac (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117) (5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G036082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G036082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((239363733075 : Int) * 1099511627776 - (957454932299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (957454932299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (957454932299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (957454932299 : Int) = (1 : Int) * 1099511627776 * (957454932299 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) / q11EdgeS004G036082P05LogDown) = N3.frac (1) (957454932299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157211684103834293328900094315662235770484473087859390810665204233233183152391899343787320649316367192011295236859205241961487428241848 : Int) * 5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 - (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875) * (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Int) = (-1787420533975331562920069232363711415000061597628249016361752132915283157898367203150766551081327788471680108098202203803865760458932138271605483698471280286859 : Int) * 1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 * 5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) = N3.frac (-1787420533975331562920069232363711415000061597628249016361752132915283157898367203150766551081327788471680108098202203803865760458932138271605483698471280286859) (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1787420533975331562920069232363711415000061597628249016361752132915283157898367203150766551081327788471680108098202203803865760458932138271605483698471280286859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000) * (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Int) = (7168203454110443669090910712843833048402530364883517549413118921838756255284298693554611533850389603450830219295364240532678520184509758078446738390140043682677 : Int) * 12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogK : Rat) * L2.lo)) = N3.frac (7168203454110443669090910712843833048402530364883517549413118921838756255284298693554611533850389603450830219295364240532678520184509758078446738390140043682677) (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157211684103834293328900094315662235770484473087859390810665204233233183152391899343787320649316367192011295236859205241961487428241848 : Int) * 5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 + (9594054973681992768938979200035564334297445114814488764318399851317916948772877771014342464702328698960656863600386918289769136121777635337354117 : Int) * 1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875) * (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) = (-8937102669876446745390925157977640417457907205725890538016234745823600784695107021580959752095676626824177089259633884568329593782458316437032739384378979643721 : Int) * 1136392783441012988300775472384176426286082320268625943727486259019997373185286576691177331146594124486783208576808445384502410888671875 * 5872833779853449562392920451038688406598198097104593508778525324925178793553449507885209350990207475872346260168110045887588027425635696640000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) = N3.frac (-8937102669876446745390925157977640417457907205725890538016234745823600784695107021580959752095676626824177089259633884568329593782458316437032739384378979643721) (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (957454932299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8937102669876446745390925157977640417457907205725890538016234745823600784695107021580959752095676626824177089259633884568329593782458316437032739384378979643721 : Int) * 957454932299 + (1 : Int) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000) * (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) = (-8937102669808974983118762264918413458525999263188977788320760184899184464640288517567345028884175638263126482383819412910272811764644771477032739384378979643721 : Int) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 * 957454932299 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) / q11EdgeS004G036082P05LogDown)) = N3.frac (-8937102669808974983118762264918413458525999263188977788320760184899184464640288517567345028884175638263126482383819412910272811764644771477032739384378979643721) (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8937102669808974983118762264918413458525999263188977788320760184899184464640288517567345028884175638263126482383819412910272811764644771477032739384378979643721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000) * (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Int) = (35841017270619901177000738632697696803673282674331280613026175267939163129869604744533722362503499265936162457444905091007044400314413920777991839360359632866999 : Int) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) / q11EdgeS004G036082P05LogDown)) + ((q11EdgeS004G036082P05LogK : Rat) * L2.hi)) = N3.frac (35841017270619901177000738632697696803673282674331280613026175267939163129869604744533722362503499265936162457444905091007044400314413920777991839360359632866999) (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (610013940574 : Int) * 12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 ≤ (7168203454110443669090910712843833048402530364883517549413118921838756255284298693554611533850389603450830219295364240532678520184509758078446738390140043682677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12615281162286317237107143409759238264532559909692010490220478603455740934066315948509029008016746403747605318587577747706840645871625992068909178139933883236352 rfl
  have hInt115 : (7168203454110443669090910712843833048402530364883517549413118921838756255284298693554611533850389603450830219295364240532678520184509758078446738390140043682677 : Int) * 1099511627776 < ((610013940574 : Int)+1) * 12920234315677589037264424992285114494516035813630105719312755714835393345817588917347460572178456446919161772369842100952693660336398532608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304953153391271800157281582525876229983475903938095229092277111379652411751272968838431564161710043171556453782264353245853014464772540539090821860066116763647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogK : Rat) * L2.lo))) = N3.frac (610013940574) 1099511627776 := root129_rdn_cert (610013940574 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((610013940577 : Int)-1) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 < (35841017270619901177000738632697696803673282674331280613026175267939163129869604744533722362503499265936162457444905091007044400314413920777991839360359632866999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8292122940490443378667732197616585861149233575795617205252007476349479476055767813815374993742853657289436125687490154508303029093564100513326582355820202164223 rfl
  have hInt119 : (35841017270619901177000738632697696803673282674331280613026175267939163129869604744533722362503499265936162457444905091007044400314413920777991839360359632866999 : Int) * 1099511627776 ≤ (610013940577 : Int) * 64601171578387945186322124961425572472580179068150528596563778574176966729087944586737302860892282234595808861849210504763468301681992663040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56309048637897501807654392763808986611430945492354911391311771097827487253032176772921927867149428577306372736161720350255165272588428562526673417644179797835776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) / q11EdgeS004G036082P05LogDown)) + ((q11EdgeS004G036082P05LogK : Rat) * L2.hi))) = N3.frac (610013940577) 1099511627776 := root129_rup_cert (610013940577 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P05LogPositive.lo = N3.frac (305006970287) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082P05LogPositive.hi = N3.frac (610013940577) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (610013940574 : Int) * 549755813888 = (305006970287 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogK : Rat) * L2.lo))) = q11EdgeS004G036082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (610013940577 : Int) * 1099511627776 = (610013940577 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P05LogY * q11EdgeS004G036082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P05LogY) * q11EdgeS004G036082P05LogP6) / ((1 : Rat) - (q11EdgeS004G036082P05LogY ^ 2))))) + ((q11EdgeS004G036082P05LogUp - q11EdgeS004G036082P05LogDown) / q11EdgeS004G036082P05LogDown)) + ((q11EdgeS004G036082P05LogK : Rat) * L2.hi))) = q11EdgeS004G036082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P05LogValue : QI := ⟨((305006970287 : Rat) / 549755813888), ((610013940577 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082P05LogValue_exact : logI q11EdgeS004G036082P05LogArgument = q11EdgeS004G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P05LogArgument q11EdgeS004G036082P05LogK q11EdgeS004G036082P05LogPositive q11EdgeS004G036082P05LogValue q11EdgeS004G036082P05LogK_exact q11EdgeS004G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05LogArgument = N3.frac (1188071345862788714310011369854721) (682172191784934858340518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt7 : (0 : Int) * 682172191784934858340518025000000 < (1188071345862788714310011369854721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188071345862788714310011369854720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P05LogPositive.lo = N3.frac (305006970287) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082P05LogPositive.hi = N3.frac (610013940577) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G036082P05LogValue.lo = N3.frac (305006970287) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082P05LogValue.hi = N3.frac (610013940577) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305006970287 : Int) * 549755813888 = (305006970287 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082P05LogPositive.lo = q11EdgeS004G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (610013940577 : Int) * 1099511627776 = (610013940577 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G036082P05LogPositive.hi = q11EdgeS004G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P05AtanMagnitude : Rat := ((21986664515570561 : Rat) / 26545393750000000)
def q11EdgeS004G036082P05AtanReduced : Rat := ((21986664515570561 : Rat) / 26545393750000000)
def q11EdgeS004G036082P05AtanRatio : Rat := ((8310476812282244 : Rat) / 172141568546711683)
def q11EdgeS004G036082P05AtanDown : Rat := ((13270278011 : Rat) / 274877906944)
def q11EdgeS004G036082P05AtanUp : Rat := ((53081112045 : Rat) / 1099511627776)
def q11EdgeS004G036082P05AtanIndex : Nat := 3
theorem q11EdgeS004G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P05AtanArgument = q11EdgeS004G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P05AtanArgument = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt5 : (0 : Int) * 26545393750000000 ≤ (21986664515570561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21986664515570561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P05AtanMagnitude = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21986664515570561 : Int) * 26545393750000000 = (21986664515570561 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P05AtanArgument = q11EdgeS004G036082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P05AtanMagnitude = q11EdgeS004G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P05AtanMagnitude = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (21986664515570561 : Int) * 1 ≤ (1 : Int) * 26545393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4558729234429439 rfl
  have hBridge6 : q11EdgeS004G036082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P05AtanReduced = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hInt8 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21986664515570561 : Int) * 26545393750000000 = (21986664515570561 : Int) * 26545393750000000 := rfl
  have hBridge11 : q11EdgeS004G036082P05AtanMagnitude = q11EdgeS004G036082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P05AtanIndex_exact : atIdx q11EdgeS004G036082P05AtanReduced = q11EdgeS004G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P05AtanReduced = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt12 : (1 : Int) * 26545393750000000 ≤ (21986664515570561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149347922374564488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt24 : (3 : Int) * 26545393750000000 ≤ (21986664515570561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96257134874564488 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt36 : (5 : Int) * 26545393750000000 ≤ (21986664515570561 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43166347374564488 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P05AtanIndex]
theorem q11EdgeS004G036082P05AtanRatio_exact : (q11EdgeS004G036082P05AtanReduced - (q11EdgeS004G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P05AtanReduced * ((q11EdgeS004G036082P05AtanIndex : Rat) / 4)) = q11EdgeS004G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P05AtanReduced = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21986664515570561 : Int) * 4 - (3 : Int) * 26545393750000000) * (26545393750000000 : Int) = (2077619203070561 : Int) * 26545393750000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P05AtanReduced - ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2077619203070561) (26545393750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (106181575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21986664515570561 : Int) * (3 : Int) * (106181575000000000 : Int) = (65959993546711683 : Int) * 26545393750000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P05AtanReduced * ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (65959993546711683) (106181575000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (106181575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106181575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 106181575000000000 + (65959993546711683 : Int) * 1) * (106181575000000000 : Int) = (172141568546711683 : Int) * 1 * 106181575000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P05AtanReduced * ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (172141568546711683) (106181575000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26545393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (106181575000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172141568546711683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172141568546711683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2077619203070561 : Int) * 106181575000000000 * (172141568546711683 : Int) = (8310476812282244 : Int) * 26545393750000000 * (172141568546711683 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P05AtanReduced - ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P05AtanReduced * ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8310476812282244) (172141568546711683) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P05AtanRatio = N3.frac (8310476812282244) (172141568546711683) := rfl
  have hInt35 : (172141568546711683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (172141568546711683 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8310476812282244 : Int) * 172141568546711683 = (8310476812282244 : Int) * 172141568546711683 := rfl
  have hBridge38 : ((q11EdgeS004G036082P05AtanReduced - ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P05AtanReduced * ((q11EdgeS004G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P05AtanDown_exact : rdn q11EdgeS004G036082P05AtanRatio = q11EdgeS004G036082P05AtanDown := by
  have hBridge1 : q11EdgeS004G036082P05AtanRatio = N3.frac (8310476812282244) (172141568546711683) := rfl
  have hInt2 : 0 < (172141568546711683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53081112044 : Int) * 172141568546711683 ≤ (8310476812282244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9244596895199292 rfl
  have hInt4 : (8310476812282244 : Int) * 1099511627776 < ((53081112044 : Int)+1) * 172141568546711683 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162896971651512390 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P05AtanRatio) = N3.frac (53081112044) 1099511627776 := root129_rdn_cert (53081112044 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53081112044 : Int) * 274877906944 = (13270278011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P05AtanRatio) = q11EdgeS004G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P05AtanUp_exact : rup q11EdgeS004G036082P05AtanRatio = q11EdgeS004G036082P05AtanUp := by
  have hBridge1 : q11EdgeS004G036082P05AtanRatio = N3.frac (8310476812282244) (172141568546711683) := rfl
  have hInt2 : 0 < (172141568546711683 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53081112045 : Int)-1) * 172141568546711683 < (8310476812282244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9244596895199291 rfl
  have hInt4 : (8310476812282244 : Int) * 1099511627776 ≤ (53081112045 : Int) * 172141568546711683 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162896971651512391 rfl
  have hBridge5 : (rup q11EdgeS004G036082P05AtanRatio) = N3.frac (53081112045) 1099511627776 := root129_rup_cert (53081112045 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P05AtanUp = N3.frac (53081112045) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53081112045 : Int) * 1099511627776 = (53081112045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P05AtanRatio) = q11EdgeS004G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P05AtanH0 : Rat := ((8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G036082P05AtanH1 : Rat := ((37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G036082P05AtanH2 : Rat := ((298435138379178924747864035253417184652167739099747528781684692056785133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G036082P05AtanH3 : Rat := ((564167496438967173500065922727002430100066279375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G036082P05AtanH4 : Rat := ((829551598478654486565407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P05AtanP1 : Rat := ((176100278489230116121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G036082P05AtanP2 : Rat := ((31011308083984403149106869795767144086641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G036082P05AtanP3 : Rat := ((5461099989904966597213590795734829284545523641981914914839561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G036082P05AtanP4 : Rat := ((961701229079796393559626100616575911327735139410905569553156081866858254114662881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G036082P05AtanP5 : Rat := ((169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G036082P05AtanP6 : Rat := ((29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G036082P05AtanH6_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 6 0 = q11EdgeS004G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P05AtanH5_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 5 1 = q11EdgeS004G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-176100278489230116121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH6)) = q11EdgeS004G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 5 0 q11EdgeS004G036082P05AtanH6 q11EdgeS004G036082P05AtanH5 q11EdgeS004G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1b842ca671793e6b : q11EdgeS004G036082P05AtanH4 = N3.frac (829551598478654486565407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanH4_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 4 2 = q11EdgeS004G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH4 = N3.frac (829551598478654486565407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b842ca671793e6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-176100278489230116121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-176100278489230116121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH5) = N3.frac (-176100278489230116121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-176100278489230116121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829551598478654486565407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH5)) = N3.frac (829551598478654486565407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829551598478654486565407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829551598478654486565407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH5)) = q11EdgeS004G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 4 1 q11EdgeS004G036082P05AtanH5 q11EdgeS004G036082P05AtanH4 q11EdgeS004G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a03711bc7a8cc51d : q11EdgeS004G036082P05AtanH3 = N3.frac (564167496438967173500065922727002430100066279375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanH3_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 3 3 = q11EdgeS004G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH3 = N3.frac (564167496438967173500065922727002430100066279375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a03711bc7a8cc51d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH4 = N3.frac (829551598478654486565407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1b842ca671793e6b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-176100278489230116121 : Int) * (829551598478654486565407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-146084267513277057002188739285377701071626247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH4) = N3.frac (-146084267513277057002188739285377701071626247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-146084267513277057002188739285377701071626247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564167496438967173500065922727002430100066279375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH4)) = N3.frac (564167496438967173500065922727002430100066279375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564167496438967173500065922727002430100066279375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564167496438967173500065922727002430100066279375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH4)) = q11EdgeS004G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 3 2 q11EdgeS004G036082P05AtanH4 q11EdgeS004G036082P05AtanH3 q11EdgeS004G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_602d4c447d6a9777 : q11EdgeS004G036082P05AtanH2 = N3.frac (298435138379178924747864035253417184652167739099747528781684692056785133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanH2_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 2 4 = q11EdgeS004G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH2 = N3.frac (298435138379178924747864035253417184652167739099747528781684692056785133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_602d4c447d6a9777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH3 = N3.frac (564167496438967173500065922727002430100066279375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a03711bc7a8cc51d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-176100278489230116121 : Int) * (564167496438967173500065922727002430100066279375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-99350053237473859080765606291296051424183651476467777758427677304375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH3) = N3.frac (-99350053237473859080765606291296051424183651476467777758427677304375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-99350053237473859080765606291296051424183651476467777758427677304375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298435138379178924747864035253417184652167739099747528781684692056785133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH3)) = N3.frac (298435138379178924747864035253417184652167739099747528781684692056785133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298435138379178924747864035253417184652167739099747528781684692056785133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298435138379178924747864035253417184652167739099747528781684692056785133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH3)) = q11EdgeS004G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 2 3 q11EdgeS004G036082P05AtanH3 q11EdgeS004G036082P05AtanH2 q11EdgeS004G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2bb6138a27762323 : q11EdgeS004G036082P05AtanH1 = N3.frac (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanH1_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 1 5 = q11EdgeS004G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH1 = N3.frac (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2bb6138a27762323
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH2 = N3.frac (298435138379178924747864035253417184652167739099747528781684692056785133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_602d4c447d6a9777
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-176100278489230116121 : Int) * (298435138379178924747864035253417184652167739099747528781684692056785133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-52554510979545335463672345597362009280972999067533931542407191087190645260516090943536429093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH2) = N3.frac (-52554510979545335463672345597362009280972999067533931542407191087190645260516090943536429093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-52554510979545335463672345597362009280972999067533931542407191087190645260516090943536429093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH2)) = N3.frac (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH2)) = q11EdgeS004G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 1 4 q11EdgeS004G036082P05AtanH2 q11EdgeS004G036082P05AtanH1 q11EdgeS004G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f8cb9c4f2bbf948 : q11EdgeS004G036082P05AtanH0 = N3.frac (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanH0_exact : hsum (-q11EdgeS004G036082P05AtanDown ^ 2) 0 6 = q11EdgeS004G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge8 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (-176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P05AtanH0 = N3.frac (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f8cb9c4f2bbf948
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P05AtanH1 = N3.frac (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2bb6138a27762323
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-176100278489230116121 : Int) * (37591870331681757538777203976207946406950162915878967980213468312981775774365946239325647079387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6619938834340184797681502426186263409700941363546749800464025729001757655927736540328137557023268346967966515497827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH1) = N3.frac (-6619938834340184797681502426186263409700941363546749800464025729001757655927736540328137557023268346967966515497827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6619938834340184797681502426186263409700941363546749800464025729001757655927736540328137557023268346967966515497827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH1)) = N3.frac (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P05AtanDown ^ 2)) * q11EdgeS004G036082P05AtanH1)) = q11EdgeS004G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P05AtanDown ^ 2) 0 5 q11EdgeS004G036082P05AtanH1 q11EdgeS004G036082P05AtanH0 q11EdgeS004G036082P05AtanH1_exact hBridge33
theorem q11EdgeS004G036082P05AtanP0_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f7dce8eac572d0b1 : q11EdgeS004G036082P05AtanP1 = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP1_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP1 = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7dce8eac572d0b1
  have hBridge2 : q11EdgeS004G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP0 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176100278489230116121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (176100278489230116121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP0 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 0 q11EdgeS004G036082P05AtanP0 q11EdgeS004G036082P05AtanP1 q11EdgeS004G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43a48336b5a5f31c : q11EdgeS004G036082P05AtanP2 = N3.frac (31011308083984403149106869795767144086641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP2_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP2 = N3.frac (31011308083984403149106869795767144086641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_43a48336b5a5f31c
  have hBridge2 : q11EdgeS004G036082P05AtanP1 = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f7dce8eac572d0b1
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176100278489230116121 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (31011308083984403149106869795767144086641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP1 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (31011308083984403149106869795767144086641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31011308083984403149106869795767144086641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (31011308083984403149106869795767144086641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP1 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 1 q11EdgeS004G036082P05AtanP1 q11EdgeS004G036082P05AtanP2 q11EdgeS004G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce3ecb1359b99737 : q11EdgeS004G036082P05AtanP3 = N3.frac (5461099989904966597213590795734829284545523641981914914839561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP3_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP3 = N3.frac (5461099989904966597213590795734829284545523641981914914839561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce3ecb1359b99737
  have hBridge2 : q11EdgeS004G036082P05AtanP2 = N3.frac (31011308083984403149106869795767144086641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_43a48336b5a5f31c
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31011308083984403149106869795767144086641 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5461099989904966597213590795734829284545523641981914914839561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP2 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (5461099989904966597213590795734829284545523641981914914839561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5461099989904966597213590795734829284545523641981914914839561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5461099989904966597213590795734829284545523641981914914839561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP2 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 2 q11EdgeS004G036082P05AtanP2 q11EdgeS004G036082P05AtanP3 q11EdgeS004G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ab8f325b7731aacd : q11EdgeS004G036082P05AtanP4 = N3.frac (961701229079796393559626100616575911327735139410905569553156081866858254114662881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP4_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP4 = N3.frac (961701229079796393559626100616575911327735139410905569553156081866858254114662881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab8f325b7731aacd
  have hBridge2 : q11EdgeS004G036082P05AtanP3 = N3.frac (5461099989904966597213590795734829284545523641981914914839561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ce3ecb1359b99737
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5461099989904966597213590795734829284545523641981914914839561 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (961701229079796393559626100616575911327735139410905569553156081866858254114662881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP3 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (961701229079796393559626100616575911327735139410905569553156081866858254114662881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (961701229079796393559626100616575911327735139410905569553156081866858254114662881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (961701229079796393559626100616575911327735139410905569553156081866858254114662881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP3 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 3 q11EdgeS004G036082P05AtanP3 q11EdgeS004G036082P05AtanP4 q11EdgeS004G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ccff4b1073cc20ee : q11EdgeS004G036082P05AtanP5 = N3.frac (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP5_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP5 = N3.frac (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ccff4b1073cc20ee
  have hBridge2 : q11EdgeS004G036082P05AtanP4 = N3.frac (961701229079796393559626100616575911327735139410905569553156081866858254114662881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ab8f325b7731aacd
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (961701229079796393559626100616575911327735139410905569553156081866858254114662881 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP4 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP4 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 4 q11EdgeS004G036082P05AtanP4 q11EdgeS004G036082P05AtanP5 q11EdgeS004G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b3b5e7c952f0fda9 : q11EdgeS004G036082P05AtanP6 = N3.frac (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanP6_exact : (q11EdgeS004G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P05AtanP6 = N3.frac (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b3b5e7c952f0fda9
  have hBridge2 : q11EdgeS004G036082P05AtanP5 = N3.frac (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ccff4b1073cc20ee
  have hBridge3 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13270278011 : Int) * (13270278011 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (176100278489230116121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P05AtanDown ^ 2) = (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanDown) := pow_two q11EdgeS004G036082P05AtanDown
  have hBridge10 : (q11EdgeS004G036082P05AtanDown ^ 2) = N3.frac (176100278489230116121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169355854264387033065664777490847883134907369956908488571988577120400689549947223342344765320398404601 : Int) * (176100278489230116121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P05AtanP5 * (q11EdgeS004G036082P05AtanDown ^ 2)) = N3.frac (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P05AtanP5 * (q11EdgeS004G036082P05AtanDown ^ 2)) = q11EdgeS004G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P05AtanDown ^ 2) 5 q11EdgeS004G036082P05AtanP5 q11EdgeS004G036082P05AtanP6 q11EdgeS004G036082P05AtanP5_exact hBridge19
def q11EdgeS004G036082P05AtanSeries : QI := ⟨((111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909 : Rat) / (45045 * 2 ^ 494)), ((111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G036082P05AtanShifted : QI := ⟨((151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P05AtanPositive : QI := ⟨((151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Rat) / (4295825958251953125 * 2 ^ 494)), ((151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082P05AtanValue : QI := ⟨((380288441537 : Rat) / 549755813888), ((190144220769 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_13d550b4e338d97b : q11EdgeS004G036082P05AtanSeries.lo = N3.frac (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ae740ae61c20a3e : q11EdgeS004G036082P05AtanSeries.hi = N3.frac (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanSeries_exact : atser q11EdgeS004G036082P05AtanRatio = q11EdgeS004G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P05AtanRatio q11EdgeS004G036082P05AtanDown q11EdgeS004G036082P05AtanUp q11EdgeS004G036082P05AtanH0 q11EdgeS004G036082P05AtanP6 q11EdgeS004G036082P05AtanSeries
    q11EdgeS004G036082P05AtanDown_exact q11EdgeS004G036082P05AtanUp_exact q11EdgeS004G036082P05AtanH0_exact q11EdgeS004G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05AtanDown = N3.frac (13270278011) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082P05AtanUp = N3.frac (53081112045) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P05AtanH0 = N3.frac (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2f8cb9c4f2bbf948
  have hBridge7 : q11EdgeS004G036082P05AtanP6 = N3.frac (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b3b5e7c952f0fda9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13270278011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13270278011 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13270278011 : Int) * (8526377028072339219611498119261165101252880094396626544227088264627962363483936936494073898266491275115217407635322013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (113147393589123892863343363454799294809396683267091157542435648388648598047876477680068012283974870186284821056027437216018156143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) = N3.frac (113147393589123892863343363454799294809396683267091157542435648388648598047876477680068012283974870186284821056027437216018156143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13270278011 : Int) * (29823613099740026269995980792548300385675836234498202970684058073971573953636594062484153649963769395107584330930370672721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) = N3.frac (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat)) = N3.frac (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((113147393589123892863343363454799294809396683267091157542435648388648598047876477680068012283974870186284821056027437216018156143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) - ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat))) = N3.frac (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((113147393589123892863343363454799294809396683267091157542435648388648598047876477680068012283974870186284821056027437216018156143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (395767637126051620427290012969732063263456868956698542500883533487271989276004027672316624217059599950570947326073445110288763837931 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111139279494742397032810383689231973360775086437069798198807575808421789033963728150572137742104712305166056240709359741038048585583945088103153766412739 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) + ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat))) = N3.frac (111139279494742397032810383689231973360775086437069798198807575808421789033963728150572137742104712305166056240709359741038048585583945088103153766412739) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53081112045 : Int) * 274877906944 - (13270278011 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G036082P05AtanUp - q11EdgeS004G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((111139279494742397032810383689231973360775086437069798198807575808421789033963728150572137742104712305166056240709359741038048585583945088103153766412739 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) + ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P05AtanUp - q11EdgeS004G036082P05AtanDown)) = N3.frac (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G036082P05AtanSeries.lo = N3.frac (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13d550b4e338d97b
  have hBridge52 : q11EdgeS004G036082P05AtanSeries.hi = N3.frac (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ae740ae61c20a3e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) - ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat))) = q11EdgeS004G036082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanH0) + ((q11EdgeS004G036082P05AtanDown * q11EdgeS004G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P05AtanUp - q11EdgeS004G036082P05AtanDown)) = q11EdgeS004G036082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aab4622504485983 : q11EdgeS004G036082P05AtanShifted.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39fe9fd2845e4d98 : q11EdgeS004G036082P05AtanShifted.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanShifted_exact : atanS q11EdgeS004G036082P05AtanReduced = q11EdgeS004G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P05AtanReduced q11EdgeS004G036082P05AtanRatio q11EdgeS004G036082P05AtanIndex q11EdgeS004G036082P05AtanSeries q11EdgeS004G036082P05AtanShifted
    q11EdgeS004G036082P05AtanIndex_exact q11EdgeS004G036082P05AtanRatio_exact q11EdgeS004G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P05AtanSeries.lo = N3.frac (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13d550b4e338d97b
  have hBridge9 : q11EdgeS004G036082P05AtanSeries.hi = N3.frac (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8ae740ae61c20a3e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (111139279494742394290140658405694243799655296556826599783051473938500889502840841083777252059396800536011850416486332083581383615894970473802020369550909 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P05AtanSeries.lo) = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (111139279496837785854307702881858807980059256949067223804705831298046091499377609541488490347303321961447750948593170799326321224624973320446254385902019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P05AtanSeries.hi) = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P05AtanShifted.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aab4622504485983
  have hBridge21 : q11EdgeS004G036082P05AtanShifted.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fe9fd2845e4d98
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P05AtanSeries.lo) = q11EdgeS004G036082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P05AtanSeries.hi) = q11EdgeS004G036082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a156611caafd3254 : q11EdgeS004G036082P05AtanPositive.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9da9781417ac0a86 : q11EdgeS004G036082P05AtanPositive.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P05AtanPositive_exact : atanP q11EdgeS004G036082P05AtanMagnitude = q11EdgeS004G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P05AtanMagnitude q11EdgeS004G036082P05AtanReduced q11EdgeS004G036082P05AtanShifted q11EdgeS004G036082P05AtanPositive
    q11EdgeS004G036082P05AtanReduced_exact q11EdgeS004G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05AtanMagnitude = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hInt5 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (21986664515570561 : Int) * 1 ≤ (1 : Int) * 26545393750000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4558729234429439 rfl
  have hBridge8 : q11EdgeS004G036082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P05AtanShifted.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aab4622504485983
  have hBridge10 : q11EdgeS004G036082P05AtanShifted.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39fe9fd2845e4d98
  have hBridge11 : q11EdgeS004G036082P05AtanPositive.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a156611caafd3254
  have hBridge12 : q11EdgeS004G036082P05AtanPositive.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9da9781417ac0a86
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G036082P05AtanShifted.lo = q11EdgeS004G036082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G036082P05AtanShifted.hi = q11EdgeS004G036082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G036082P05AtanValue_exact : atanI q11EdgeS004G036082P05AtanArgument = q11EdgeS004G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P05AtanArgument q11EdgeS004G036082P05AtanMagnitude q11EdgeS004G036082P05AtanPositive q11EdgeS004G036082P05AtanValue
    q11EdgeS004G036082P05AtanMagnitude_exact q11EdgeS004G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05AtanArgument = N3.frac (21986664515570561) (26545393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26545393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26545393749999999 rfl
  have hInt7 : (0 : Int) * 26545393750000000 ≤ (21986664515570561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21986664515570561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P05AtanPositive.lo = N3.frac (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a156611caafd3254
  have hBridge10 : q11EdgeS004G036082P05AtanPositive.hi = N3.frac (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9da9781417ac0a86
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (760576883074 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 161746685523245571506770498665692331947215641254208244657499106806528149917190765198572532752025554151343004798191776993976404340881390966819572697487047090407898873856 rfl
  have hInt13 : (151987485760123799683806386592963936869013860213325739251983009745307143003364139367787357835635288769895163140414321078195988743415789494443169041896405505912741361581 : Int) * 1099511627776 < ((760576883074 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 57970757365791725466017075109359505931605613958828670171330151390854459418959769736301199142497876850054501627376600081532117634858516551339553830512952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P05AtanPositive.lo) = N3.frac (760576883074) 1099511627776 := root129_rdn_cert (760576883074 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((760576883076 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161746973354592440679562044433891593711477778979118485448350565361022522905320914455550831305305777889762815652838763740439134521706853702104251402781888578199522115583 rfl
  have hInt17 : (151987485760323631795782146943202042252649317960005818862923045195728271844437396159869860673539184649510432049397280513430263753115322071218483206605825184854240331859 : Int) * 1099511627776 ≤ (760576883076 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 57970469534444856293225529341160244167343476233918429380478692836360086430829620479322900589217653111634690772729613335069387454033053816054875125218111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS004G036082P05AtanPositive.hi) = N3.frac (760576883076) 1099511627776 := root129_rup_cert (760576883076 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P05AtanValue.lo = N3.frac (380288441537) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G036082P05AtanValue.hi = N3.frac (190144220769) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760576883074 : Int) * 549755813888 = (380288441537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P05AtanPositive.lo) = q11EdgeS004G036082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (760576883076 : Int) * 274877906944 = (190144220769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P05AtanPositive.hi) = q11EdgeS004G036082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P05 : EV := ⟨⟨((104191020087 : Rat) / 1099511627776), ((104191020091 : Rat) / 1099511627776)⟩, ⟨((305006970287 : Rat) / 1099511627776), ((610013940577 : Rat) / 2199023255552)⟩, ⟨((380288441537 : Rat) / 549755813888), ((190144220769 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G036082P05AtU_exact : edge q11EdgeS004G036082P05U q11EdgeS004G036082Y = q11EdgeS004G036082P05 := by
  refine q11Edge082_exact q11EdgeS004G036082P05U q11EdgeS004G036082Y q11EdgeS004G036082P05LogArgument q11EdgeS004G036082P05AtanArgument q11EdgeS004G036082P05LogValue q11EdgeS004G036082P05AtanValue q11EdgeS004G036082P05
    q11EdgeS004G036082P05LogArgument_exact q11EdgeS004G036082P05AtanArgument_exact q11EdgeS004G036082P05LogValue_exact q11EdgeS004G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P05U = N3.frac (21986664515570561) (26118426288445000) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (26118426288445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26118426288444999 rfl
  have hInt18 : (0 : Int) * 26118426288445000 ≤ (21986664515570561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21986664515570561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P05LogValue.lo = N3.frac (305006970287) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082P05LogValue.hi = N3.frac (610013940577) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (305006970287 : Int) * (1099511627776 : Int) = (305006970287 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) = N3.frac (305006970287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (610013940577 : Int) * (2199023255552 : Int) = (610013940577 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) = N3.frac (610013940577) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P05AtanValue.lo = N3.frac (380288441537) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G036082P05AtanValue.hi = N3.frac (190144220769) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((305006970287 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-794504657489 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-794504657489) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21986664515570561 : Int) * (-794504657489 : Int) * (28717513403355632049848320000 : Int) = (-17468507360268938674716581329 : Int) * 26118426288445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (-17468507360268938674716581329) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (380288441537 : Int) * (179484458770972700311552 : Int) = (126186330239669002421875 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.lo) = N3.frac (126186330239669002421875) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17468507360268938674716581329 : Int) * 179484458770972700311552 + (126186330239669002421875 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (2721305478078101712783418671 : Int) * 28717513403355632049848320000 * 179484458770972700311552 := rfl
  have hBridge57 : ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.lo)) = N3.frac (2721305478078101712783418671) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((610013940577 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1589009314975 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1589009314975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (26118426288445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2297401072268450563987865600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21986664515570561 : Int) * (-1589009314975 : Int) * (2297401072268450563987865600 : Int) = (-1397480588818876694235458039 : Int) * 26118426288445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1397480588818876694235458039) (2297401072268450563987865600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (190144220769 : Int) * (89742229385486350155776 : Int) = (63093165120000409921875 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.hi) = N3.frac (63093165120000409921875) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2297401072268450563987865600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2297401072268450563987865600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1397480588818876694235458039 : Int) * 89742229385486350155776 + (63093165120000409921875 : Int) * 2297401072268450563987865600) * (2297401072268450563987865600 : Int) = (217704438253133799764541961 : Int) * 2297401072268450563987865600 * 89742229385486350155776 := rfl
  have hBridge77 : ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.hi)) = N3.frac (217704438253133799764541961) (2297401072268450563987865600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (104191020087 : Int) * 28717513403355632049848320000 ≤ (2721305478078101712783418671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19681106172262996270116765696 rfl
  have hInt80 : (2721305478078101712783418671 : Int) * 1099511627776 < ((104191020087 : Int)+1) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9036407231092635779731554303 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.lo))) = N3.frac (104191020087) 1099511627776 := root129_rdn_cert (104191020087 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2297401072268450563987865600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((104191020091 : Int)-1) * 2297401072268450563987865600 < (217704438253133799764541961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253151526604041820345204735 rfl
  have hInt84 : (217704438253133799764541961 : Int) * 1099511627776 ≤ (104191020091 : Int) * 2297401072268450563987865600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44249545664408743642660864 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.hi))) = N3.frac (104191020091) 1099511627776 := root129_rup_cert (104191020091 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P05.g.lo = N3.frac (104191020087) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (104191020087 : Int) * 1099511627776 = (104191020087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.lo))) = q11EdgeS004G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P05.g.hi = N3.frac (104191020091) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (104191020091 : Int) * 1099511627776 = (104191020091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P05AtanValue.hi))) = q11EdgeS004G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P05.l.lo = N3.frac (305006970287) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (305006970287 : Int) * 1099511627776 = (305006970287 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.lo) = q11EdgeS004G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P05.l.hi = N3.frac (610013940577) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (610013940577 : Int) * 2199023255552 = (610013940577 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P05LogValue.hi) = q11EdgeS004G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P05.a.lo = N3.frac (380288441537) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (380288441537 : Int) * 549755813888 = (380288441537 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G036082P05AtanValue.lo = q11EdgeS004G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P05.a.hi = N3.frac (190144220769) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (190144220769 : Int) * 274877906944 = (190144220769 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G036082P05AtanValue.hi = q11EdgeS004G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P05_exact : edge (q11EdgeS004G036082X - pinnedEdge 5) q11EdgeS004G036082Y = q11EdgeS004G036082P05 := by
  rw [q11EdgeS004G036082P05U_exact]
  exact q11EdgeS004G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
