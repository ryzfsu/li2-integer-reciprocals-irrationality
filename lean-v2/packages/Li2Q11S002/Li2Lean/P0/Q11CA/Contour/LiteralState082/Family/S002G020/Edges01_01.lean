/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P01U : Rat := ((1267666879555884528143 : Rat) / 628728332909587722500)
def q11EdgeS002G020082P01LogArgument : Rat := ((1619199161654934060786262810022765759028449 : Rat) / 395299316603269367977557564922737006250000)
def q11EdgeS002G020082P01AtanArgument : Rat := ((1267666879555884528143 : Rat) / 110543403837500000000)
theorem q11EdgeS002G020082P01U_exact : q11EdgeS002G020082X - pinnedEdge 1 = q11EdgeS002G020082P01U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (12 : Int) * 1257456665819175445000) * (628728332909587722500 : Int) = (1267666879555884528143 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 1) = N3.frac (1267666879555884528143) (628728332909587722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P01U = N3.frac (1267666879555884528143) (628728332909587722500) := rfl
  have hInt9 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1267666879555884528143 : Int) * 628728332909587722500 = (1267666879555884528143 : Int) * 628728332909587722500 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 1) = q11EdgeS002G020082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P01LogArgument_exact : q11EdgeS002G020082P01U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P01LogArgument := by
  have hBridge1 : q11EdgeS002G020082P01U = N3.frac (1267666879555884528143) (628728332909587722500) := rfl
  have hInt2 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1267666879555884528143 : Int) * (1267666879555884528143 : Int) * (395299316603269367977557564922737006250000 : Int) = (1606979317522953451059856560022765759028449 : Int) * 628728332909587722500 * 628728332909587722500 := rfl
  have hBridge6 : (q11EdgeS002G020082P01U * q11EdgeS002G020082P01U) = N3.frac (1606979317522953451059856560022765759028449) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01U ^ 2) = (q11EdgeS002G020082P01U * q11EdgeS002G020082P01U) := pow_two q11EdgeS002G020082P01U
  have hBridge8 : (q11EdgeS002G020082P01U ^ 2) = N3.frac (1606979317522953451059856560022765759028449) (395299316603269367977557564922737006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1606979317522953451059856560022765759028449 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 395299316603269367977557564922737006250000) * (395299316603269367977557564922737006250000 : Int) = (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P01U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P01LogArgument = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := rfl
  have hInt23 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 = (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P01U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P01AtanArgument_exact : q11EdgeS002G020082P01U / q11EdgeS002G020082Y = q11EdgeS002G020082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P01U = N3.frac (1267666879555884528143) (628728332909587722500) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1267666879555884528143 : Int) * 251491333163835089 * (110543403837500000000 : Int) = (1267666879555884528143 : Int) * 628728332909587722500 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P01U / q11EdgeS002G020082Y) = N3.frac (1267666879555884528143) (110543403837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P01AtanArgument = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hInt10 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1267666879555884528143 : Int) * 110543403837500000000 = (1267666879555884528143 : Int) * 110543403837500000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P01U / q11EdgeS002G020082Y) = q11EdgeS002G020082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P01LogK : Int := 2
def q11EdgeS002G020082P01LogDown : Rat := ((281484218279 : Rat) / 274877906944)
def q11EdgeS002G020082P01LogUp : Rat := ((1125936873117 : Rat) / 1099511627776)
def q11EdgeS002G020082P01LogY : Rat := ((6606311335 : Rat) / 556362125223)
theorem q11EdgeS002G020082P01LogK_exact : logRed q11EdgeS002G020082P01LogArgument = q11EdgeS002G020082P01LogK := by
  have hBridge1 : q11EdgeS002G020082P01LogArgument = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := rfl
  have hInt2 : (395299316603269367977557564922737006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20270731711922649842444870345733857055951 : Int) * 1619199161654934060786262810022765759028449 + (83031643151102224702757529835496273912671 : Int) * 395299316603269367977557564922737006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P01LogArgument.num = (1619199161654934060786262810022765759028449 : Int) ∧ q11EdgeS002G020082P01LogArgument.den = (395299316603269367977557564922737006250000 : Nat) := N3.canonical hInt2 (-20270731711922649842444870345733857055951) (83031643151102224702757529835496273912671) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1619199161654934060786262810022765759028449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1619199161654934060786262810022765759028449 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1619199161654934060786262810022765759028449 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395299316603269367977557564922737006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395299316603269367977557564922737006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395299316603269367977557564922737006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1619199161654934060786262810022765759028449 : Int) * 1 * (1581197266413077471910230259690948025000000 : Int) = (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P01LogArgument / pow2z (2 : Int)) = N3.frac (1619199161654934060786262810022765759028449) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1619199161654934060786262810022765759028449 : Int) * 3 ≤ (4 : Int) * 1581197266413077471910230259690948025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1467191580687507705282132608695494822914653 rfl
  have hBridge42 : (q11EdgeS002G020082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1581197266413077471910230259690948025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581197266413077471910230259690948024999999 rfl
  have hInt45 : (2 : Int) * 1581197266413077471910230259690948025000000 ≤ (1619199161654934060786262810022765759028449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695202952138647238538327910686401227085347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1619199161654934060786262810022765759028449 : Int) - (Nat.log2 395299316603269367977557564922737006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G020082P01LogDown_exact : rdn (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK) = q11EdgeS002G020082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogArgument = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := rfl
  have hInt10 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1619199161654934060786262810022765759028449 : Int) * 1 * (1581197266413077471910230259690948025000000 : Int) = (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK) = N3.frac (1619199161654934060786262810022765759028449) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1581197266413077471910230259690948025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1125936873116 : Int) * 1581197266413077471910230259690948025000000 ≤ (1619199161654934060786262810022765759028449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43853263782570619872351528750332382599424 rfl
  have hInt18 : (1619199161654934060786262810022765759028449 : Int) * 1099511627776 < ((1125936873116 : Int)+1) * 1581197266413077471910230259690948025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1537344002630506852037878730940615642400575 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK)) = N3.frac (1125936873116) 1099511627776 := root129_rdn_cert (1125936873116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P01LogDown = N3.frac (281484218279) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125936873116 : Int) * 274877906944 = (281484218279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK)) = q11EdgeS002G020082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P01LogUp_exact : rup (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK) = q11EdgeS002G020082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G020082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogArgument = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := rfl
  have hInt10 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1581197266413077471910230259690948025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1619199161654934060786262810022765759028449 : Int) * 1 * (1581197266413077471910230259690948025000000 : Int) = (1619199161654934060786262810022765759028449 : Int) * 395299316603269367977557564922737006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK) = N3.frac (1619199161654934060786262810022765759028449) (1581197266413077471910230259690948025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1581197266413077471910230259690948025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1125936873117 : Int)-1) * 1581197266413077471910230259690948025000000 < (1619199161654934060786262810022765759028449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43853263782570619872351528750332382599423 rfl
  have hInt18 : (1619199161654934060786262810022765759028449 : Int) * 1099511627776 ≤ (1125936873117 : Int) * 1581197266413077471910230259690948025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1537344002630506852037878730940615642400576 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK)) = N3.frac (1125936873117) 1099511627776 := root129_rup_cert (1125936873117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P01LogUp = N3.frac (1125936873117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1125936873117 : Int) * 1099511627776 = (1125936873117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P01LogArgument / pow2z q11EdgeS002G020082P01LogK)) = q11EdgeS002G020082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P01LogY_exact : logCoordinate q11EdgeS002G020082P01LogDown = q11EdgeS002G020082P01LogY := by
  have hBridge1 : q11EdgeS002G020082P01LogDown = N3.frac (281484218279) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((281484218279 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (6606311335 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P01LogDown - (1 : Rat)) = N3.frac (6606311335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((281484218279 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (556362125223 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P01LogDown + (1 : Rat)) = N3.frac (556362125223) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6606311335 : Int) * 274877906944 * (556362125223 : Int) = (6606311335 : Int) * 274877906944 * (556362125223 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P01LogDown - (1 : Rat)) / (q11EdgeS002G020082P01LogDown + (1 : Rat))) = N3.frac (6606311335) (556362125223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P01LogDown = ((q11EdgeS002G020082P01LogDown - (1 : Rat)) / (q11EdgeS002G020082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P01LogDown = N3.frac (6606311335) (556362125223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt23 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6606311335 : Int) * 556362125223 = (6606311335 : Int) * 556362125223 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P01LogDown = q11EdgeS002G020082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P01LogH0 : Rat := ((72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916 : Rat) / 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991)
def q11EdgeS002G020082P01LogH1 : Rat := ((78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213 : Rat) / 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679)
def q11EdgeS002G020082P01LogH2 : Rat := ((761304777999963011796540064002597510320749874943335282396967728881862176 : Rat) / 3806140529492560112172140132214160113762110525771699418035026427227177755)
def q11EdgeS002G020082P01LogH3 : Rat := ((351357548898182343324164596400052736619132191517 : Rat) / 2459233125308410475302448642375981971278576818319)
def q11EdgeS002G020082P01LogH4 : Rat := ((126122953642751074301372 : Rat) / 1134975652736394820265673)
def q11EdgeS002G020082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P01LogP1 : Rat := ((43643349454949482225 : Rat) / 309538814382653132799729)
def q11EdgeS002G020082P01LogP2 : Rat := ((1904741951646839267208974426795590950625 : Rat) / 95814277609418589946848648404259037842022473441)
def q11EdgeS002G020082P01LogP3 : Rat := ((83129318617225495559671037515236263863288912024739290140625 : Rat) / 29658237892149819055886806225045403483860601499519735724948257874497489)
def q11EdgeS002G020082P01LogP4 : Rat := ((3628041902363410177032465586410924190126895068472762184858272393216391187890625 : Rat) / 9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481)
def q11EdgeS002G020082P01LogP5 : Rat := ((158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625 : Rat) / 2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649)
def q11EdgeS002G020082P01LogP6 : Rat := ((6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625 : Rat) / 879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121)
theorem q11EdgeS002G020082P01LogH6_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 6 0 = q11EdgeS002G020082P01LogH6 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P01LogH5_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 5 1 = q11EdgeS002G020082P01LogH5 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 309538814382653132799729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH6)) = q11EdgeS002G020082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 5 0 q11EdgeS002G020082P01LogH6 q11EdgeS002G020082P01LogH5 q11EdgeS002G020082P01LogH6_exact hBridge32
theorem q11EdgeS002G020082P01LogH4_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 4 2 = q11EdgeS002G020082P01LogH4 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH4 = N3.frac (126122953642751074301372) (1134975652736394820265673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3404926958209184460797019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (1 : Int) * (3404926958209184460797019 : Int) = (43643349454949482225 : Int) * 309538814382653132799729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH5) = N3.frac (43643349454949482225) (3404926958209184460797019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3404926958209184460797019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1134975652736394820265673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3404926958209184460797019 + (43643349454949482225 : Int) * 9) * (1134975652736394820265673 : Int) = (126122953642751074301372 : Int) * 9 * 3404926958209184460797019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH5)) = N3.frac (126122953642751074301372) (1134975652736394820265673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1134975652736394820265673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1134975652736394820265673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126122953642751074301372 : Int) * 1134975652736394820265673 = (126122953642751074301372 : Int) * 1134975652736394820265673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH5)) = q11EdgeS002G020082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 4 1 q11EdgeS002G020082P01LogH5 q11EdgeS002G020082P01LogH4 q11EdgeS002G020082P01LogH5_exact hBridge32
theorem q11EdgeS002G020082P01LogH3_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 3 3 = q11EdgeS002G020082P01LogH3 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH3 = N3.frac (351357548898182343324164596400052736619132191517) (2459233125308410475302448642375981971278576818319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH4 = N3.frac (126122953642751074301372) (1134975652736394820265673) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1134975652736394820265673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351319017901201496471778377482283138754082402617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (126122953642751074301372 : Int) * (351319017901201496471778377482283138754082402617 : Int) = (5504428140120978912316988252799695007112700 : Int) * 309538814382653132799729 * 1134975652736394820265673 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH4) = N3.frac (5504428140120978912316988252799695007112700) (351319017901201496471778377482283138754082402617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351319017901201496471778377482283138754082402617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2459233125308410475302448642375981971278576818319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351319017901201496471778377482283138754082402617 + (5504428140120978912316988252799695007112700 : Int) * 7) * (2459233125308410475302448642375981971278576818319 : Int) = (351357548898182343324164596400052736619132191517 : Int) * 7 * 351319017901201496471778377482283138754082402617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH4)) = N3.frac (351357548898182343324164596400052736619132191517) (2459233125308410475302448642375981971278576818319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2459233125308410475302448642375981971278576818319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2459233125308410475302448642375981971278576818319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351357548898182343324164596400052736619132191517 : Int) * 2459233125308410475302448642375981971278576818319 = (351357548898182343324164596400052736619132191517 : Int) * 2459233125308410475302448642375981971278576818319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH4)) = q11EdgeS002G020082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 3 2 q11EdgeS002G020082P01LogH4 q11EdgeS002G020082P01LogH3 q11EdgeS002G020082P01LogH4_exact hBridge32
theorem q11EdgeS002G020082P01LogH2_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 2 4 = q11EdgeS002G020082P01LogH2 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH2 = N3.frac (761304777999963011796540064002597510320749874943335282396967728881862176) (3806140529492560112172140132214160113762110525771699418035026427227177755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH3 = N3.frac (351357548898182343324164596400052736619132191517) (2459233125308410475302448642375981971278576818319) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2459233125308410475302448642375981971278576818319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761228105898512022434428026442832022752422105154339883607005285445435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (351357548898182343324164596400052736619132191517 : Int) * (761228105898512022434428026442832022752422105154339883607005285445435551 : Int) = (15334420290197872422407511953097513665553957799079757992488687285325 : Int) * 309538814382653132799729 * 2459233125308410475302448642375981971278576818319 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH3) = N3.frac (15334420290197872422407511953097513665553957799079757992488687285325) (761228105898512022434428026442832022752422105154339883607005285445435551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761228105898512022434428026442832022752422105154339883607005285445435551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3806140529492560112172140132214160113762110525771699418035026427227177755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761228105898512022434428026442832022752422105154339883607005285445435551 + (15334420290197872422407511953097513665553957799079757992488687285325 : Int) * 5) * (3806140529492560112172140132214160113762110525771699418035026427227177755 : Int) = (761304777999963011796540064002597510320749874943335282396967728881862176 : Int) * 5 * 761228105898512022434428026442832022752422105154339883607005285445435551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH3)) = N3.frac (761304777999963011796540064002597510320749874943335282396967728881862176) (3806140529492560112172140132214160113762110525771699418035026427227177755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3806140529492560112172140132214160113762110525771699418035026427227177755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3806140529492560112172140132214160113762110525771699418035026427227177755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (761304777999963011796540064002597510320749874943335282396967728881862176 : Int) * 3806140529492560112172140132214160113762110525771699418035026427227177755 = (761304777999963011796540064002597510320749874943335282396967728881862176 : Int) * 3806140529492560112172140132214160113762110525771699418035026427227177755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH3)) = q11EdgeS002G020082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 2 3 q11EdgeS002G020082P01LogH3 q11EdgeS002G020082P01LogH2 q11EdgeS002G020082P01LogH3_exact hBridge32
theorem q11EdgeS002G020082P01LogH1_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 1 5 = q11EdgeS002G020082P01LogH1 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH1 = N3.frac (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213) (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH2 = N3.frac (761304777999963011796540064002597510320749874943335282396967728881862176) (3806140529492560112172140132214160113762110525771699418035026427227177755) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3806140529492560112172140132214160113762110525771699418035026427227177755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (761304777999963011796540064002597510320749874943335282396967728881862176 : Int) * (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) = (6645178093595024455485851658347033842781937421871517246573661414880623176380959833002364320 : Int) * 309538814382653132799729 * 3806140529492560112172140132214160113762110525771699418035026427227177755 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH2) = N3.frac (6645178093595024455485851658347033842781937421871517246573661414880623176380959833002364320) (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 + (6645178093595024455485851658347033842781937421871517246573661414880623176380959833002364320 : Int) * 3) * (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) = (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213 : Int) * 3 * 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH2)) = N3.frac (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213) (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213 : Int) * 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 = (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213 : Int) * 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH2)) = q11EdgeS002G020082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 1 4 q11EdgeS002G020082P01LogH2 q11EdgeS002G020082P01LogH1 q11EdgeS002G020082P01LogH2_exact hBridge32
theorem q11EdgeS002G020082P01LogH0_exact : hsum (q11EdgeS002G020082P01LogY ^ 2) 0 6 = q11EdgeS002G020082P01LogH0 := by
  have hBridge1 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt2 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge6 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge8 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P01LogH0 = N3.frac (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916) (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P01LogH1 = N3.frac (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213) (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679) := rfl
  have hInt19 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (43643349454949482225 : Int) * (78549860302952973453243397684916391453975094494777486307821152240155778144300771832595822286213 : Int) * (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) = (3428179002839240624682173698185852131698928470744936670719425339129510619480061066150956527886505574147720106063925 : Int) * 309538814382653132799729 * 235629645374578135286363735499774133260396937672066844371723735736222692563373172618288459765679 := rfl
  have hBridge23 : ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH1) = N3.frac (3428179002839240624682173698185852131698928470744936670719425339129510619480061066150956527886505574147720106063925) (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 + (3428179002839240624682173698185852131698928470744936670719425339129510619480061066150956527886505574147720106063925 : Int) * 1) * (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) = (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916 : Int) * 1 * 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH1)) = N3.frac (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916) (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916 : Int) * 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 = (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916 : Int) * 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P01LogY ^ 2) * q11EdgeS002G020082P01LogH1)) = q11EdgeS002G020082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 0 5 q11EdgeS002G020082P01LogH1 q11EdgeS002G020082P01LogH0 q11EdgeS002G020082P01LogH1_exact hBridge32
theorem q11EdgeS002G020082P01LogP0_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P01LogP0 := by
  have hBridge1 : q11EdgeS002G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P01LogP1_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P01LogP1 := by
  have hBridge1 : q11EdgeS002G020082P01LogP1 = N3.frac (43643349454949482225) (309538814382653132799729) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (43643349454949482225 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 1 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP0 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43643349454949482225 : Int) * 309538814382653132799729 = (43643349454949482225 : Int) * 309538814382653132799729 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP0 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 0 q11EdgeS002G020082P01LogP0 q11EdgeS002G020082P01LogP1 q11EdgeS002G020082P01LogP0_exact hBridge19
theorem q11EdgeS002G020082P01LogP2_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P01LogP2 := by
  have hBridge1 : q11EdgeS002G020082P01LogP2 = N3.frac (1904741951646839267208974426795590950625) (95814277609418589946848648404259037842022473441) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP1 = N3.frac (43643349454949482225) (309538814382653132799729) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95814277609418589946848648404259037842022473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43643349454949482225 : Int) * (43643349454949482225 : Int) * (95814277609418589946848648404259037842022473441 : Int) = (1904741951646839267208974426795590950625 : Int) * 309538814382653132799729 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP1 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (1904741951646839267208974426795590950625) (95814277609418589946848648404259037842022473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95814277609418589946848648404259037842022473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95814277609418589946848648404259037842022473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1904741951646839267208974426795590950625 : Int) * 95814277609418589946848648404259037842022473441 = (1904741951646839267208974426795590950625 : Int) * 95814277609418589946848648404259037842022473441 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP1 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 1 q11EdgeS002G020082P01LogP1 q11EdgeS002G020082P01LogP2 q11EdgeS002G020082P01LogP1_exact hBridge19
theorem q11EdgeS002G020082P01LogP3_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P01LogP3 := by
  have hBridge1 : q11EdgeS002G020082P01LogP3 = N3.frac (83129318617225495559671037515236263863288912024739290140625) (29658237892149819055886806225045403483860601499519735724948257874497489) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP2 = N3.frac (1904741951646839267208974426795590950625) (95814277609418589946848648404259037842022473441) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (95814277609418589946848648404259037842022473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29658237892149819055886806225045403483860601499519735724948257874497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1904741951646839267208974426795590950625 : Int) * (43643349454949482225 : Int) * (29658237892149819055886806225045403483860601499519735724948257874497489 : Int) = (83129318617225495559671037515236263863288912024739290140625 : Int) * 95814277609418589946848648404259037842022473441 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP2 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (83129318617225495559671037515236263863288912024739290140625) (29658237892149819055886806225045403483860601499519735724948257874497489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29658237892149819055886806225045403483860601499519735724948257874497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29658237892149819055886806225045403483860601499519735724948257874497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83129318617225495559671037515236263863288912024739290140625 : Int) * 29658237892149819055886806225045403483860601499519735724948257874497489 = (83129318617225495559671037515236263863288912024739290140625 : Int) * 29658237892149819055886806225045403483860601499519735724948257874497489 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP2 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 2 q11EdgeS002G020082P01LogP2 q11EdgeS002G020082P01LogP3 q11EdgeS002G020082P01LogP2_exact hBridge19
theorem q11EdgeS002G020082P01LogP4_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P01LogP4 := by
  have hBridge1 : q11EdgeS002G020082P01LogP4 = N3.frac (3628041902363410177032465586410924190126895068472762184858272393216391187890625) (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP3 = N3.frac (83129318617225495559671037515236263863288912024739290140625) (29658237892149819055886806225045403483860601499519735724948257874497489) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (29658237892149819055886806225045403483860601499519735724948257874497489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83129318617225495559671037515236263863288912024739290140625 : Int) * (43643349454949482225 : Int) * (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 : Int) = (3628041902363410177032465586410924190126895068472762184858272393216391187890625 : Int) * 29658237892149819055886806225045403483860601499519735724948257874497489 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP3 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (3628041902363410177032465586410924190126895068472762184858272393216391187890625) (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3628041902363410177032465586410924190126895068472762184858272393216391187890625 : Int) * 9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 = (3628041902363410177032465586410924190126895068472762184858272393216391187890625 : Int) * 9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP3 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 3 q11EdgeS002G020082P01LogP3 q11EdgeS002G020082P01LogP4 q11EdgeS002G020082P01LogP3_exact hBridge19
theorem q11EdgeS002G020082P01LogP5_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P01LogP5 := by
  have hBridge1 : q11EdgeS002G020082P01LogP5 = N3.frac (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625) (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP4 = N3.frac (3628041902363410177032465586410924190126895068472762184858272393216391187890625) (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3628041902363410177032465586410924190126895068472762184858272393216391187890625 : Int) * (43643349454949482225 : Int) * (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 : Int) = (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625 : Int) * 9180375793814732543624561123367823373781698870340266663833392301411273736235318413699550380481 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP4 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625) (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625 : Int) * 2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 = (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625 : Int) * 2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP4 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 4 q11EdgeS002G020082P01LogP4 q11EdgeS002G020082P01LogP5 q11EdgeS002G020082P01LogP4_exact hBridge19
theorem q11EdgeS002G020082P01LogP6_exact : (q11EdgeS002G020082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P01LogP6 := by
  have hBridge1 : q11EdgeS002G020082P01LogP6 = N3.frac (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625) (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121) := rfl
  have hBridge2 : q11EdgeS002G020082P01LogP5 = N3.frac (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625) (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649) := rfl
  have hBridge3 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hInt4 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge8 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge10 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge9.trans hBridge8
  have hInt11 : (2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158339900582046020157217143744437427395031392141694025476361175111038953435443894017017533681640625 : Int) * (43643349454949482225 : Int) * (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 : Int) = (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625 : Int) * 2841682638804620405062756300169710921244328407860465695474354147084966007664156193784043190932477109286374042723689649 * 309538814382653132799729 := rfl
  have hBridge15 : (q11EdgeS002G020082P01LogP5 * (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625) (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625 : Int) * 879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 = (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625 : Int) * 879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 := rfl
  have hBridge19 : (q11EdgeS002G020082P01LogP5 * (q11EdgeS002G020082P01LogY ^ 2)) = q11EdgeS002G020082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01LogY ^ 2) 5 q11EdgeS002G020082P01LogP5 q11EdgeS002G020082P01LogP6 q11EdgeS002G020082P01LogP5_exact hBridge19
def q11EdgeS002G020082P01LogPositive : QI := ⟨((1550359465641 : Rat) / 1099511627776), ((1550359465643 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P01LogPositive_exact : logPos q11EdgeS002G020082P01LogArgument q11EdgeS002G020082P01LogK = q11EdgeS002G020082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P01LogArgument q11EdgeS002G020082P01LogK q11EdgeS002G020082P01LogDown q11EdgeS002G020082P01LogUp q11EdgeS002G020082P01LogY q11EdgeS002G020082P01LogH0 q11EdgeS002G020082P01LogP6 q11EdgeS002G020082P01LogPositive
    q11EdgeS002G020082P01LogDown_exact q11EdgeS002G020082P01LogUp_exact q11EdgeS002G020082P01LogY_exact q11EdgeS002G020082P01LogH0_exact q11EdgeS002G020082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01LogDown = N3.frac (281484218279) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G020082P01LogUp = N3.frac (1125936873117) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P01LogY = N3.frac (6606311335) (556362125223) := rfl
  have hBridge7 : q11EdgeS002G020082P01LogH0 = N3.frac (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916) (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991) := rfl
  have hBridge8 : q11EdgeS002G020082P01LogP6 = N3.frac (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625) (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (281484218279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281484218278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (556362125223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556362125222 rfl
  have hInt15 : (0 : Int) * 556362125223 ≤ (6606311335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6606311335 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G020082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6606311335 : Int) * (72939949241654762970568760544720766164069461396889364453845809200519923707332822368189926190461465643924414816680764916 : Int) * (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) = (481864013449468514769206674183489571919576552553615142132387653663642059881088047028514652824858949364170935486680084341041122860 : Int) * 556362125223 * 72936521062651923729944078371022580311937762468418619517175089775180794196713342307123775233933579138350267096574700991 := rfl
  have hBridge21 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0) = N3.frac (481864013449468514769206674183489571919576552553615142132387653663642059881088047028514652824858949364170935486680084341041122860) (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (481864013449468514769206674183489571919576552553615142132387653663642059881088047028514652824858949364170935486680084341041122860 : Int) * (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) = (963728026898937029538413348366979143839153105107230284264775307327284119762176094057029305649717898728341870973360168682082245720 : Int) * 1 * 40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) = N3.frac (963728026898937029538413348366979143839153105107230284264775307327284119762176094057029305649717898728341870973360168682082245720) (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (489382286982886955488034206379668023228697435260043763432831901268362129923345288461896843754743424191423211743745464332393564079821581041567694551166983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6606311335 : Int) * (6910483613764193377142275674869502095888721230476372197564352740267662391237555583764792707666998976662025332275390625 : Int) * (489382286982886955488034206379668023228697435260043763432831901268362129923345288461896843754743424191423211743745464332393564079821581041567694551166983 : Int) = (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 556362125223 * 879611074867351342064513929842512944017921868322807176705002880746324145477938499175005053477925545822958050973052522159740567599204267305121 := rfl
  have hBridge31 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) = N3.frac (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375) (489382286982886955488034206379668023228697435260043763432831901268362129923345288461896843754743424191423211743745464332393564079821581041567694551166983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (556362125223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6606311335 : Int) * (6606311335 : Int) * (309538814382653132799729 : Int) = (43643349454949482225 : Int) * 556362125223 * 556362125223 := rfl
  have hBridge36 : (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) = N3.frac (43643349454949482225) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G020082P01LogY ^ 2) = (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogY) := pow_two q11EdgeS002G020082P01LogY
  have hBridge38 : (q11EdgeS002G020082P01LogY ^ 2) = N3.frac (43643349454949482225) (309538814382653132799729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 309538814382653132799729 - (43643349454949482225 : Int) * 1) * (309538814382653132799729 : Int) = (309495171033198183317504 : Int) * 1 * 309538814382653132799729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2)) = N3.frac (309495171033198183317504) (309538814382653132799729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (489382286982886955488034206379668023228697435260043763432831901268362129923345288461896843754743424191423211743745464332393564079821581041567694551166983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (309538814382653132799729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (489313286646982543462339730351388744462058416291836218655271199451043354239165120633784789528699955084452254829459272392670470256410714330773445209489408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (309495171033198183317504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 309538814382653132799729 * (489313286646982543462339730351388744462058416291836218655271199451043354239165120633784789528699955084452254829459272392670470256410714330773445209489408 : Int) = (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 489382286982886955488034206379668023228697435260043763432831901268362129923345288461896843754743424191423211743745464332393564079821581041567694551166983 * (309495171033198183317504 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))) = N3.frac (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375) (489313286646982543462339730351388744462058416291836218655271199451043354239165120633784789528699955084452254829459272392670470256410714330773445209489408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (489313286646982543462339730351388744462058416291836218655271199451043354239165120633784789528699955084452254829459272392670470256410714330773445209489408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * (244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 : Int) = (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 1 * 489313286646982543462339730351388744462058416291836218655271199451043354239165120633784789528699955084452254829459272392670470256410714330773445209489408 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2)))) = N3.frac (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375) (244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G020082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G020082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G020082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G020082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1125936873117 : Int) * 274877906944 - (281484218279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1125936873116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (281484218279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1125936873116 : Int) = (1 : Int) * 1099511627776 * (281484218279 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) / q11EdgeS002G020082P01LogDown) = N3.frac (1) (1125936873116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((963728026898937029538413348366979143839153105107230284264775307327284119762176094057029305649717898728341870973360168682082245720 : Int) * 244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 - (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993) * (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) = (40673068706532700279149311492101886501007255893372121303669212700674449717898148295135112626440412570945014692673052756574059720947419732487103219052495 : Int) * 40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 * 244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) = N3.frac (40673068706532700279149311492101886501007255893372121303669212700674449717898148295135112626440412570945014692673052756574059720947419732487103219052495) (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G020082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((40673068706532700279149311492101886501007255893372121303669212700674449717898148295135112626440412570945014692673052756574059720947419732487103219052495 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) * (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Int) = (1151483509090264652587863844297505761739247861005424290215420798075544304418978181589758517455432424028587835460216485604528483171690478986801651919555507566818514170651 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogK : Rat) * L2.lo)) = N3.frac (1151483509090264652587863844297505761739247861005424290215420798075544304418978181589758517455432424028587835460216485604528483171690478986801651919555507566818514170651) (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((963728026898937029538413348366979143839153105107230284264775307327284119762176094057029305649717898728341870973360168682082245720 : Int) * 244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 + (45652806227942152724546945698585166341875915963551205098448242899968568989185868130717892038585836744955738416668054427490234375 : Int) * 40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993) * (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) = (40673068706532700279149950631389077691145399550611901495997998963497939434769526570535712186406261173098844743161592958288489101285253085249088082333745 : Int) * 40579117864789126618700992565446190682070891804236749574599359096715403938336420247710861561662260075435411744019990427128524195993 * 244656643323491271731169865175694372231029208145918109327635599725521677119582560316892394764349977542226127414729636196335235128205357165386722604744704 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) = N3.frac (40673068706532700279149950631389077691145399550611901495997998963497939434769526570535712186406261173098844743161592958288489101285253085249088082333745) (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1125936873116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((40673068706532700279149950631389077691145399550611901495997998963497939434769526570535712186406261173098844743161592958288489101285253085249088082333745 : Int) * 1125936873116 + (1 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) * (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) = (40673068708053741595191829747872485619040647800449932744167464624567724100569841575055722591726671668557662730839628621423268875435799260759208483016753 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 * 1125936873116 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) / q11EdgeS002G020082P01LogDown)) = N3.frac (40673068708053741595191829747872485619040647800449932744167464624567724100569841575055722591726671668557662730839628621423268875435799260759208483016753) (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G020082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((40673068708053741595191829747872485619040647800449932744167464624567724100569841575055722591726671668557662730839628621423268875435799260759208483016753 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928) * (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Int) = (1151483509090989941608148359326602115709904146300690218794623765165166862971366654946042617723300663880562867105451297172998663176904499923300674668387796785871503232229 : Int) * 1712596503264438902118189056229860605617204457021426765293449198078651739837077922218246763350449842795582891903107453374346645897437500157707058233212928 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) / q11EdgeS002G020082P01LogDown)) + ((q11EdgeS002G020082P01LogK : Rat) * L2.hi)) = N3.frac (1151483509090989941608148359326602115709904146300690218794623765165166862971366654946042617723300663880562867105451297172998663176904499923300674668387796785871503232229) (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1550359465641 : Int) * 816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 ≤ (1151483509090264652587863844297505761739247861005424290215420798075544304418978181589758517455432424028587835460216485604528483171690478986801651919555507566818514170651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447822782620379310386199177220004178242125163099259356319529835929214484930077309904700873099741559967059867627216804574771267606953284055249088554509601346203655602176 rfl
  have hInt114 : (1151483509090264652587863844297505761739247861005424290215420798075544304418978181589758517455432424028587835460216485604528483171690478986801651919555507566818514170651 : Int) * 1099511627776 < ((1550359465641 : Int)+1) * 816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368806867144844622890067424452101899723231881607765582880608827400220739525316444204799422229566874898692777819134939778688398596277335450493489109490398653796344397823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogK : Rat) * L2.lo))) = N3.frac (1550359465641) 1099511627776 := root129_rdn_cert (1550359465641 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1550359465643 : Int)-1) * 816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 < (1151483509090989941608148359326602115709904146300690218794623765165166862971366654946042617723300663880562867105451297172998663176904499923300674668387796785871503232229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428656844156242779398400732170871284280062037303847702519247803986299773142220640026606606907493457862546243570148355869907928551907097751350833359877437640153134792703 rfl
  have hInt118 : (1151483509090989941608148359326602115709904146300690218794623765165166862971366654946042617723300663880562867105451297172998663176904499923300674668387796785871503232229 : Int) * 1099511627776 ≤ (1550359465643 : Int) * 816629649765223933276266601672106077965357044707024939200138663329435224455393754109500295329308434865752645446351744353459666203230619505742577664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387972805608981153877865869501234793685295007403177236680890859343135451313173114082893688421814977003206401876203388483551737651323521754391744304122562359846865207296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) / q11EdgeS002G020082P01LogDown)) + ((q11EdgeS002G020082P01LogK : Rat) * L2.hi))) = N3.frac (1550359465643) 1099511627776 := root129_rup_cert (1550359465643 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G020082P01LogPositive.lo = N3.frac (1550359465641) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G020082P01LogPositive.hi = N3.frac (1550359465643) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1550359465641 : Int) * 1099511627776 = (1550359465641 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogK : Rat) * L2.lo))) = q11EdgeS002G020082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1550359465643 : Int) * 1099511627776 = (1550359465643 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P01LogY * q11EdgeS002G020082P01LogP6) / ((1 : Rat) - (q11EdgeS002G020082P01LogY ^ 2))))) + ((q11EdgeS002G020082P01LogUp - q11EdgeS002G020082P01LogDown) / q11EdgeS002G020082P01LogDown)) + ((q11EdgeS002G020082P01LogK : Rat) * L2.hi))) = q11EdgeS002G020082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G020082P01LogValue : QI := ⟨((1550359465641 : Rat) / 1099511627776), ((1550359465643 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P01LogValue_exact : logI q11EdgeS002G020082P01LogArgument = q11EdgeS002G020082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P01LogArgument q11EdgeS002G020082P01LogK q11EdgeS002G020082P01LogPositive q11EdgeS002G020082P01LogValue q11EdgeS002G020082P01LogK_exact q11EdgeS002G020082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01LogArgument = N3.frac (1619199161654934060786262810022765759028449) (395299316603269367977557564922737006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395299316603269367977557564922737006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395299316603269367977557564922737006249999 rfl
  have hInt7 : (0 : Int) * 395299316603269367977557564922737006250000 < (1619199161654934060786262810022765759028449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1619199161654934060786262810022765759028448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P01LogPositive.lo = N3.frac (1550359465641) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P01LogPositive.hi = N3.frac (1550359465643) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082P01LogValue.lo = N3.frac (1550359465641) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P01LogValue.hi = N3.frac (1550359465643) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1550359465641 : Int) * 1099511627776 = (1550359465641 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P01LogPositive.lo = q11EdgeS002G020082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1550359465643 : Int) * 1099511627776 = (1550359465643 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082P01LogPositive.hi = q11EdgeS002G020082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P01AtanMagnitude : Rat := ((1267666879555884528143 : Rat) / 110543403837500000000)
def q11EdgeS002G020082P01AtanReduced : Rat := ((110543403837500000000 : Rat) / 1267666879555884528143)
def q11EdgeS002G020082P01AtanRatio : Rat := ((110543403837500000000 : Rat) / 1267666879555884528143)
def q11EdgeS002G020082P01AtanDown : Rat := ((47939943787 : Rat) / 549755813888)
def q11EdgeS002G020082P01AtanUp : Rat := ((95879887575 : Rat) / 1099511627776)
def q11EdgeS002G020082P01AtanIndex : Nat := 0
theorem q11EdgeS002G020082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P01AtanArgument = q11EdgeS002G020082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P01AtanArgument = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt5 : (0 : Int) * 110543403837500000000 ≤ (1267666879555884528143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267666879555884528143 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P01AtanMagnitude = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hInt8 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267666879555884528143 : Int) * 110543403837500000000 = (1267666879555884528143 : Int) * 110543403837500000000 := rfl
  have hBridge11 : q11EdgeS002G020082P01AtanArgument = q11EdgeS002G020082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P01AtanMagnitude = q11EdgeS002G020082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P01AtanMagnitude = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt5 : (1 : Int) * 110543403837500000000 < (1267666879555884528143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157123475718384528142 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 110543403837500000000 * (1267666879555884528143 : Int) = (110543403837500000000 : Int) * 1 * (1267666879555884528143 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P01AtanMagnitude) = N3.frac (110543403837500000000) (1267666879555884528143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P01AtanReduced = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hInt14 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (110543403837500000000 : Int) * 1267666879555884528143 = (110543403837500000000 : Int) * 1267666879555884528143 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P01AtanMagnitude) = q11EdgeS002G020082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P01AtanIndex_exact : atIdx q11EdgeS002G020082P01AtanReduced = q11EdgeS002G020082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P01AtanReduced = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1267666879555884528143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1267666879555884528142 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (110543403837500000000 : Int) * 8 < (1 : Int) * 1267666879555884528143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383319648855884528142 rfl
  have hBridge13 : q11EdgeS002G020082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P01AtanIndex]
theorem q11EdgeS002G020082P01AtanRatio_exact : (q11EdgeS002G020082P01AtanReduced - (q11EdgeS002G020082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P01AtanReduced * ((q11EdgeS002G020082P01AtanIndex : Rat) / 4)) = q11EdgeS002G020082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P01AtanReduced = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((110543403837500000000 : Int) * 1 - (0 : Int) * 1267666879555884528143) * (1267666879555884528143 : Int) = (110543403837500000000 : Int) * 1267666879555884528143 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P01AtanReduced - ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (110543403837500000000) (1267666879555884528143) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110543403837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1267666879555884528143 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P01AtanReduced * ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P01AtanReduced * ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (110543403837500000000 : Int) * 1 * (1267666879555884528143 : Int) = (110543403837500000000 : Int) * 1267666879555884528143 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P01AtanReduced - ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P01AtanReduced * ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (110543403837500000000) (1267666879555884528143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P01AtanRatio = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hInt35 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1267666879555884528143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (110543403837500000000 : Int) * 1267666879555884528143 = (110543403837500000000 : Int) * 1267666879555884528143 := rfl
  have hBridge38 : ((q11EdgeS002G020082P01AtanReduced - ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P01AtanReduced * ((q11EdgeS002G020082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P01AtanDown_exact : rdn q11EdgeS002G020082P01AtanRatio = q11EdgeS002G020082P01AtanDown := by
  have hBridge1 : q11EdgeS002G020082P01AtanRatio = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hInt2 : 0 < (1267666879555884528143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95879887574 : Int) * 1267666879555884528143 ≤ (110543403837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167742381923121004918 rfl
  have hInt4 : (110543403837500000000 : Int) * 1099511627776 < ((95879887574 : Int)+1) * 1267666879555884528143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099924497632763523224 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P01AtanRatio) = N3.frac (95879887574) 1099511627776 := root129_rdn_cert (95879887574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95879887574 : Int) * 549755813888 = (47939943787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P01AtanRatio) = q11EdgeS002G020082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P01AtanUp_exact : rup q11EdgeS002G020082P01AtanRatio = q11EdgeS002G020082P01AtanUp := by
  have hBridge1 : q11EdgeS002G020082P01AtanRatio = N3.frac (110543403837500000000) (1267666879555884528143) := rfl
  have hInt2 : 0 < (1267666879555884528143 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95879887575 : Int)-1) * 1267666879555884528143 < (110543403837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167742381923121004917 rfl
  have hInt4 : (110543403837500000000 : Int) * 1099511627776 ≤ (95879887575 : Int) * 1267666879555884528143 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1099924497632763523225 rfl
  have hBridge5 : (rup q11EdgeS002G020082P01AtanRatio) = N3.frac (95879887575) 1099511627776 := root129_rup_cert (95879887575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P01AtanUp = N3.frac (95879887575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95879887575 : Int) * 1099511627776 = (95879887575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P01AtanRatio) = q11EdgeS002G020082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P01AtanH0 : Rat := ((8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G020082P01AtanH1 : Rat := ((9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G020082P01AtanH2 : Rat := ((19028336330355923148327942223912325612136101981041443145080217601950319437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G020082P01AtanH3 : Rat := ((8989889950006746806788149268171770786141334549135 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G020082P01AtanH4 : Rat := ((3303861860047523751329663 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G020082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P01AtanP1 : Rat := ((2298238210300719901369 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G020082P01AtanP2 : Rat := ((5281898871286256035757766678059381088074161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G020082P01AtanP3 : Rat := ((12139061808934317576835861025019194798165143981022655598077426409 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G020082P01AtanP4 : Rat := ((27898455686495025505253709410654282675122335288373801931318760910835187265739835853921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G020082P01AtanP5 : Rat := ((64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G020082P01AtanP6 : Rat := ((147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G020082P01AtanH6_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 6 0 = q11EdgeS002G020082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P01AtanH5_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 5 1 = q11EdgeS002G020082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2298238210300719901369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH6)) = q11EdgeS002G020082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 5 0 q11EdgeS002G020082P01AtanH6 q11EdgeS002G020082P01AtanH5 q11EdgeS002G020082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5519ebc92e88fdf8 : q11EdgeS002G020082P01AtanH4 = N3.frac (3303861860047523751329663) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanH4_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 4 2 = q11EdgeS002G020082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH4 = N3.frac (3303861860047523751329663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5519ebc92e88fdf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2298238210300719901369 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2298238210300719901369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH5) = N3.frac (-2298238210300719901369) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2298238210300719901369 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303861860047523751329663 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH5)) = N3.frac (3303861860047523751329663) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303861860047523751329663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303861860047523751329663 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH5)) = q11EdgeS002G020082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 4 1 q11EdgeS002G020082P01AtanH5 q11EdgeS002G020082P01AtanH4 q11EdgeS002G020082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e9f4ab6ae8cdf3f : q11EdgeS002G020082P01AtanH3 = N3.frac (8989889950006746806788149268171770786141334549135) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanH3_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 3 3 = q11EdgeS002G020082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH3 = N3.frac (8989889950006746806788149268171770786141334549135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e9f4ab6ae8cdf3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH4 = N3.frac (3303861860047523751329663) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5519ebc92e88fdf8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2298238210300719901369 : Int) * (3303861860047523751329663 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7593061568316428513878662037175771139964008647 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH4) = N3.frac (-7593061568316428513878662037175771139964008647) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7593061568316428513878662037175771139964008647 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989889950006746806788149268171770786141334549135 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH4)) = N3.frac (8989889950006746806788149268171770786141334549135) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8989889950006746806788149268171770786141334549135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989889950006746806788149268171770786141334549135 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH4)) = q11EdgeS002G020082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 3 2 q11EdgeS002G020082P01AtanH4 q11EdgeS002G020082P01AtanH3 q11EdgeS002G020082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7eae6889c4500e0 : q11EdgeS002G020082P01AtanH2 = N3.frac (19028336330355923148327942223912325612136101981041443145080217601950319437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanH2_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 2 4 = q11EdgeS002G020082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH2 = N3.frac (19028336330355923148327942223912325612136101981041443145080217601950319437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7eae6889c4500e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH3 = N3.frac (8989889950006746806788149268171770786141334549135) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e9f4ab6ae8cdf3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2298238210300719901369 : Int) * (8989889950006746806788149268171770786141334549135 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20660908589503934088240205263917788411674417962973677166059909284265815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH3) = N3.frac (-20660908589503934088240205263917788411674417962973677166059909284265815) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20660908589503934088240205263917788411674417962973677166059909284265815 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19028336330355923148327942223912325612136101981041443145080217601950319437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH3)) = N3.frac (19028336330355923148327942223912325612136101981041443145080217601950319437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19028336330355923148327942223912325612136101981041443145080217601950319437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19028336330355923148327942223912325612136101981041443145080217601950319437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH3)) = q11EdgeS002G020082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 2 3 q11EdgeS002G020082P01AtanH3 q11EdgeS002G020082P01AtanH2 q11EdgeS002G020082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84fc638d9b2e64d2 : q11EdgeS002G020082P01AtanH1 = N3.frac (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanH1_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 1 5 = q11EdgeS002G020082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH1 = N3.frac (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84fc638d9b2e64d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH2 = N3.frac (19028336330355923148327942223912325612136101981041443145080217601950319437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a7eae6889c4500e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2298238210300719901369 : Int) * (19028336330355923148327942223912325612136101981041443145080217601950319437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-43731649632877364903791567039497805154614474364671121366708837898406738846670645533132683609253 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH2) = N3.frac (-43731649632877364903791567039497805154614474364671121366708837898406738846670645533132683609253) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-43731649632877364903791567039497805154614474364671121366708837898406738846670645533132683609253 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH2)) = N3.frac (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH2)) = q11EdgeS002G020082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 1 4 q11EdgeS002G020082P01AtanH2 q11EdgeS002G020082P01AtanH1 q11EdgeS002G020082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b8c0610a365b857 : q11EdgeS002G020082P01AtanH0 = N3.frac (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanH0_exact : hsum (-q11EdgeS002G020082P01AtanDown ^ 2) 0 6 = q11EdgeS002G020082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge8 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (-2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P01AtanH0 = N3.frac (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b8c0610a365b857
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P01AtanH1 = N3.frac (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_84fc638d9b2e64d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2298238210300719901369 : Int) * (9593241110088416170901872771342661149400556319861633368042795291143248664577703711015778294561627 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22047553279832893042783398745441332684210428880112711189429465055478557340987607560377307613463336498711013500532167363 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH1) = N3.frac (-22047553279832893042783398745441332684210428880112711189429465055478557340987607560377307613463336498711013500532167363) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22047553279832893042783398745441332684210428880112711189429465055478557340987607560377307613463336498711013500532167363 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH1)) = N3.frac (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P01AtanDown ^ 2)) * q11EdgeS002G020082P01AtanH1)) = q11EdgeS002G020082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P01AtanDown ^ 2) 0 5 q11EdgeS002G020082P01AtanH1 q11EdgeS002G020082P01AtanH0 q11EdgeS002G020082P01AtanH1_exact hBridge33
theorem q11EdgeS002G020082P01AtanP0_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_871e0fb284d768a8 : q11EdgeS002G020082P01AtanP1 = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP1_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP1 = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_871e0fb284d768a8
  have hBridge2 : q11EdgeS002G020082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP0 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2298238210300719901369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2298238210300719901369 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP0 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 0 q11EdgeS002G020082P01AtanP0 q11EdgeS002G020082P01AtanP1 q11EdgeS002G020082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56adf4db6fcc0c92 : q11EdgeS002G020082P01AtanP2 = N3.frac (5281898871286256035757766678059381088074161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP2_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP2 = N3.frac (5281898871286256035757766678059381088074161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_56adf4db6fcc0c92
  have hBridge2 : q11EdgeS002G020082P01AtanP1 = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_871e0fb284d768a8
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2298238210300719901369 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5281898871286256035757766678059381088074161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP1 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (5281898871286256035757766678059381088074161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5281898871286256035757766678059381088074161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5281898871286256035757766678059381088074161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP1 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 1 q11EdgeS002G020082P01AtanP1 q11EdgeS002G020082P01AtanP2 q11EdgeS002G020082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1a43f0a7d31bb68 : q11EdgeS002G020082P01AtanP3 = N3.frac (12139061808934317576835861025019194798165143981022655598077426409) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP3_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP3 = N3.frac (12139061808934317576835861025019194798165143981022655598077426409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1a43f0a7d31bb68
  have hBridge2 : q11EdgeS002G020082P01AtanP2 = N3.frac (5281898871286256035757766678059381088074161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_56adf4db6fcc0c92
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5281898871286256035757766678059381088074161 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12139061808934317576835861025019194798165143981022655598077426409 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP2 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (12139061808934317576835861025019194798165143981022655598077426409) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12139061808934317576835861025019194798165143981022655598077426409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12139061808934317576835861025019194798165143981022655598077426409 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP2 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 2 q11EdgeS002G020082P01AtanP2 q11EdgeS002G020082P01AtanP3 q11EdgeS002G020082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36b31fc64440368d : q11EdgeS002G020082P01AtanP4 = N3.frac (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP4_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP4 = N3.frac (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36b31fc64440368d
  have hBridge2 : q11EdgeS002G020082P01AtanP3 = N3.frac (12139061808934317576835861025019194798165143981022655598077426409) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d1a43f0a7d31bb68
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12139061808934317576835861025019194798165143981022655598077426409 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP3 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP3 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 3 q11EdgeS002G020082P01AtanP3 q11EdgeS002G020082P01AtanP4 q11EdgeS002G020082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0211b79b4adea84b : q11EdgeS002G020082P01AtanP5 = N3.frac (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP5_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP5 = N3.frac (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0211b79b4adea84b
  have hBridge2 : q11EdgeS002G020082P01AtanP4 = N3.frac (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36b31fc64440368d
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27898455686495025505253709410654282675122335288373801931318760910835187265739835853921 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP4 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP4 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 4 q11EdgeS002G020082P01AtanP4 q11EdgeS002G020082P01AtanP5 q11EdgeS002G020082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67f884bc91593359 : q11EdgeS002G020082P01AtanP6 = N3.frac (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanP6_exact : (q11EdgeS002G020082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P01AtanP6 = N3.frac (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_67f884bc91593359
  have hBridge2 : q11EdgeS002G020082P01AtanP5 = N3.frac (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0211b79b4adea84b
  have hBridge3 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47939943787 : Int) * (47939943787 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2298238210300719901369 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P01AtanDown ^ 2) = (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanDown) := pow_two q11EdgeS002G020082P01AtanDown
  have hBridge10 : (q11EdgeS002G020082P01AtanDown ^ 2) = N3.frac (2298238210300719901369) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64117296867084269433488831967051288429400510387992274499457289904325549879834364796577148752215373011917849 : Int) * (2298238210300719901369 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P01AtanP5 * (q11EdgeS002G020082P01AtanDown ^ 2)) = N3.frac (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P01AtanP5 * (q11EdgeS002G020082P01AtanDown ^ 2)) = q11EdgeS002G020082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P01AtanDown ^ 2) 5 q11EdgeS002G020082P01AtanP5 q11EdgeS002G020082P01AtanP6 q11EdgeS002G020082P01AtanP5_exact hBridge19
def q11EdgeS002G020082P01AtanSeries : QI := ⟨((1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Rat) / (45045 * 2 ^ 507)), ((1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G020082P01AtanShifted : QI := ⟨((1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Rat) / (45045 * 2 ^ 507)), ((1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G020082P01AtanPositive : QI := ⟨((534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Rat) / (859165191650390625 * 2 ^ 507)), ((534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G020082P01AtanValue : QI := ⟨((815735433367 : Rat) / 549755813888), ((101966929171 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f10a672f40f3b572 : q11EdgeS002G020082P01AtanSeries.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f363c9b5e3e8fc62 : q11EdgeS002G020082P01AtanSeries.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanSeries_exact : atser q11EdgeS002G020082P01AtanRatio = q11EdgeS002G020082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P01AtanRatio q11EdgeS002G020082P01AtanDown q11EdgeS002G020082P01AtanUp q11EdgeS002G020082P01AtanH0 q11EdgeS002G020082P01AtanP6 q11EdgeS002G020082P01AtanSeries
    q11EdgeS002G020082P01AtanDown_exact q11EdgeS002G020082P01AtanUp_exact q11EdgeS002G020082P01AtanH0_exact q11EdgeS002G020082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01AtanDown = N3.frac (47939943787) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G020082P01AtanUp = N3.frac (95879887575) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P01AtanH0 = N3.frac (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b8c0610a365b857
  have hBridge7 : q11EdgeS002G020082P01AtanP6 = N3.frac (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_67f884bc91593359
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47939943787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47939943787 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47939943787 : Int) * (8715741340832606817072216533862406464730272551738304741894784080270052702706233817626850377069815556006566809629907348797 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (417832149941547178587115052552855747911714664247523378461111492676648822347264271991509616818586711529412963056517688575346382074239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) = N3.frac (417832149941547178587115052552855747911714664247523378461111492676648822347264271991509616818586711529412963056517688575346382074239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47939943787 : Int) * (147356821601127706491895561441596915152873818081439462843136664630578993077153064452902960458878638326957834345199770012810635281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) = N3.frac (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat)) = N3.frac (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((417832149941547178587115052552855747911714664247523378461111492676648822347264271991509616818586711529412963056517688575346382074239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) - ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat))) = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((417832149941547178587115052552855747911714664247523378461111492676648822347264271991509616818586711529412963056517688575346382074239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7064277744189049585029708186584960795941379350328272036743446901148628049381780063866955833364525646449462305228134927699470125246898949147 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1641666241570664029798138492925542803979459241793844725073822274263435005986262506597548365811178573983610061120236846036207522246104870946467852862651144563 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) + ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat))) = N3.frac (1641666241570664029798138492925542803979459241793844725073822274263435005986262506597548365811178573983610061120236846036207522246104870946467852862651144563) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95879887575 : Int) * 549755813888 - (47939943787 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G020082P01AtanUp - q11EdgeS002G020082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1641666241570664029798138492925542803979459241793844725073822274263435005986262506597548365811178573983610061120236846036207522246104870946467852862651144563 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) + ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P01AtanUp - q11EdgeS002G020082P01AtanDown)) = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P01AtanSeries.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10a672f40f3b572
  have hBridge52 : q11EdgeS002G020082P01AtanSeries.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f363c9b5e3e8fc62
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) - ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat))) = q11EdgeS002G020082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanH0) + ((q11EdgeS002G020082P01AtanDown * q11EdgeS002G020082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P01AtanUp - q11EdgeS002G020082P01AtanDown)) = q11EdgeS002G020082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c42cec2de8e46ed0 : q11EdgeS002G020082P01AtanShifted.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e015c3c8d66028f8 : q11EdgeS002G020082P01AtanShifted.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanShifted_exact : atanS q11EdgeS002G020082P01AtanReduced = q11EdgeS002G020082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P01AtanReduced q11EdgeS002G020082P01AtanRatio q11EdgeS002G020082P01AtanIndex q11EdgeS002G020082P01AtanSeries q11EdgeS002G020082P01AtanShifted
    q11EdgeS002G020082P01AtanIndex_exact q11EdgeS002G020082P01AtanRatio_exact q11EdgeS002G020082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01AtanSeries.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f10a672f40f3b572
  have hBridge5 : q11EdgeS002G020082P01AtanSeries.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f363c9b5e3e8fc62
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P01AtanSeries.lo) = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P01AtanSeries.hi) = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P01AtanShifted.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c42cec2de8e46ed0
  have hBridge17 : q11EdgeS002G020082P01AtanShifted.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e015c3c8d66028f8
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P01AtanSeries.lo) = q11EdgeS002G020082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P01AtanSeries.hi) = q11EdgeS002G020082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a25ba20d9e4cf4f7 : q11EdgeS002G020082P01AtanPositive.lo = N3.frac (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db9feb1ed3fa2b5b : q11EdgeS002G020082P01AtanPositive.hi = N3.frac (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G020082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P01AtanPositive_exact : atanP q11EdgeS002G020082P01AtanMagnitude = q11EdgeS002G020082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P01AtanMagnitude q11EdgeS002G020082P01AtanReduced q11EdgeS002G020082P01AtanShifted q11EdgeS002G020082P01AtanPositive
    q11EdgeS002G020082P01AtanReduced_exact q11EdgeS002G020082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01AtanMagnitude = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt7 : (1 : Int) * 110543403837500000000 < (1267666879555884528143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157123475718384528142 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P01AtanShifted.lo = N3.frac (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c42cec2de8e46ed0
  have hBridge24 : q11EdgeS002G020082P01AtanShifted.hi = N3.frac (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e015c3c8d66028f8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1641666241587829455023844531751541833180635166628127635637340783234437291782933022951935126352965584287869704167221026225705051705128974225822533137507326323 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P01AtanShifted.hi) = N3.frac (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1641666241570615074353371262811918548101726208015528851314924499338220373899237546605166150075335975979684844957506951262432291271055913618499891852933555853 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P01AtanShifted.lo) = N3.frac (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P01AtanPositive.lo = N3.frac (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a25ba20d9e4cf4f7
  have hBridge46 : q11EdgeS002G020082P01AtanPositive.hi = N3.frac (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db9feb1ed3fa2b5b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P01AtanShifted.hi) = q11EdgeS002G020082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P01AtanShifted.lo) = q11EdgeS002G020082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P01AtanValue_exact : atanI q11EdgeS002G020082P01AtanArgument = q11EdgeS002G020082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P01AtanArgument q11EdgeS002G020082P01AtanMagnitude q11EdgeS002G020082P01AtanPositive q11EdgeS002G020082P01AtanValue
    q11EdgeS002G020082P01AtanMagnitude_exact q11EdgeS002G020082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01AtanArgument = N3.frac (1267666879555884528143) (110543403837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt7 : (0 : Int) * 110543403837500000000 ≤ (1267666879555884528143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267666879555884528143 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P01AtanPositive.lo = N3.frac (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a25ba20d9e4cf4f7
  have hBridge10 : q11EdgeS002G020082P01AtanPositive.hi = N3.frac (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db9feb1ed3fa2b5b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1631470866734 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27428122338280396682301544332544878093106767704975758166068454150267851994622546722345851537892197040163319261669445964475173200505692436891809153772625742201263275114496 rfl
  have hInt13 : (534150908867675907427626711119006503900318886474699752015285884760027173339338018272153482183511547577191860830498331730258719331423341901688962840940853160489286370413721 : Int) * 1099511627776 < ((1631470866734 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 332556936091118310677913616540500053087553976836063923089485402480323815141726489714951270798094992312526355265981783036037989204546572040860103749702574257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P01AtanPositive.lo) = N3.frac (1631470866734) 1099511627776 := root129_rdn_cert (1631470866734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1631470866736 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28454794406364046198508112470242968201310368377346586773418845119464622695747904926227080383478419988185972853086976880761116384938169787866726948751167210190240871350271 rfl
  have hInt17 : (534150908868004245683792047577146678381160431612953961052338791065591733735279779032257447909742563547727209265849877078024532061706119008592671560768195981405572790399847 : Int) * 1099511627776 ≤ (1631470866736 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 331530264023034661161707048402801962979350376163693094482135011511127044440601131511070041952508769364503701674564252119752046020114094689885185954724032789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G020082P01AtanPositive.hi) = N3.frac (1631470866736) 1099511627776 := root129_rup_cert (1631470866736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P01AtanValue.lo = N3.frac (815735433367) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G020082P01AtanValue.hi = N3.frac (101966929171) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631470866734 : Int) * 549755813888 = (815735433367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P01AtanPositive.lo) = q11EdgeS002G020082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631470866736 : Int) * 68719476736 = (101966929171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P01AtanPositive.hi) = q11EdgeS002G020082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P01 : EV := ⟨⟨((-367084551893 : Rat) / 1099511627776), ((-183542275945 : Rat) / 549755813888)⟩, ⟨((1550359465641 : Rat) / 2199023255552), ((1550359465643 : Rat) / 2199023255552)⟩, ⟨((815735433367 : Rat) / 549755813888), ((101966929171 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G020082P01AtU_exact : edge q11EdgeS002G020082P01U q11EdgeS002G020082Y = q11EdgeS002G020082P01 := by
  refine q11Edge082_exact q11EdgeS002G020082P01U q11EdgeS002G020082Y q11EdgeS002G020082P01LogArgument q11EdgeS002G020082P01AtanArgument q11EdgeS002G020082P01LogValue q11EdgeS002G020082P01AtanValue q11EdgeS002G020082P01
    q11EdgeS002G020082P01LogArgument_exact q11EdgeS002G020082P01AtanArgument_exact q11EdgeS002G020082P01LogValue_exact q11EdgeS002G020082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P01U = N3.frac (1267666879555884528143) (628728332909587722500) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (628728332909587722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628728332909587722499 rfl
  have hInt18 : (0 : Int) * 628728332909587722500 ≤ (1267666879555884528143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267666879555884528143 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P01LogValue.lo = N3.frac (1550359465641) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P01LogValue.hi = N3.frac (1550359465643) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1550359465641 : Int) * (2199023255552 : Int) = (1550359465641 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) = N3.frac (1550359465641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1550359465643 : Int) * (2199023255552 : Int) = (1550359465643 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) = N3.frac (1550359465643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P01AtanValue.lo = N3.frac (815735433367) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G020082P01AtanValue.hi = N3.frac (101966929171) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1550359465641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648663789911 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) - (1 : Rat)) = N3.frac (-648663789911) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1267666879555884528143 : Int) * (-648663789911 : Int) * (1382588225492623254006079160320000 : Int) = (-822289602437371222547126318965273 : Int) * 628728332909587722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) - (1 : Rat))) = N3.frac (-822289602437371222547126318965273) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (815735433367 : Int) * (2160294102332223834384498688 : Int) = (563588571470289708411640625 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.lo) = N3.frac (563588571470289708411640625) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (106352940422509481077390704640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-822289602437371222547126318965273 : Int) * 2160294102332223834384498688 + (563588571470289708411640625 : Int) * 1382588225492623254006079160320000) * (106352940422509481077390704640000 : Int) = (-35507147438183523781821255305021 : Int) * 1382588225492623254006079160320000 * 2160294102332223834384498688 := rfl
  have hBridge57 : ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.lo)) = N3.frac (-35507147438183523781821255305021) (106352940422509481077390704640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1550359465643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-648663789909 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) - (1 : Rat)) = N3.frac (-648663789909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1267666879555884528143 : Int) * (-648663789909 : Int) * (1382588225492623254006079160320000 : Int) = (-822289602434835888788014549908987 : Int) * 628728332909587722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) - (1 : Rat))) = N3.frac (-822289602434835888788014549908987) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270036762791527979298062336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (101966929171 : Int) * (270036762791527979298062336 : Int) = (70448571433872575585703125 : Int) * 251491333163835089 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.hi) = N3.frac (70448571433872575585703125) (270036762791527979298062336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270036762791527979298062336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-822289602434835888788014549908987 : Int) * 270036762791527979298062336 + (70448571433872575585703125 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-461592916693408301789214549908987 : Int) * 1382588225492623254006079160320000 * 270036762791527979298062336 := rfl
  have hBridge77 : ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.hi)) = N3.frac (-461592916693408301789214549908987) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (106352940422509481077390704640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-367084551893 : Int) * 106352940422509481077390704640000 ≤ (-35507147438183523781821255305021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60224381864033768158600787656704 rfl
  have hInt80 : (-35507147438183523781821255305021 : Int) * 1099511627776 < ((-367084551893 : Int)+1) * 106352940422509481077390704640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46128558558475712918789916983295 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.lo))) = N3.frac (-367084551893) 1099511627776 := root129_rdn_cert (-367084551893 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-367084551890 : Int)-1) * 1382588225492623254006079160320000 < (-461592916693408301789214549908987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1291544493256696145007259143897087 rfl
  have hInt84 : (-461592916693408301789214549908987 : Int) * 1099511627776 ≤ (-367084551890 : Int) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91043732235927108998820016422912 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.hi))) = N3.frac (-367084551890) 1099511627776 := root129_rup_cert (-367084551890 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P01.g.lo = N3.frac (-367084551893) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-367084551893 : Int) * 1099511627776 = (-367084551893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.lo))) = q11EdgeS002G020082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P01.g.hi = N3.frac (-183542275945) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-367084551890 : Int) * 549755813888 = (-183542275945 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P01AtanValue.hi))) = q11EdgeS002G020082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P01.l.lo = N3.frac (1550359465641) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1550359465641 : Int) * 2199023255552 = (1550359465641 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.lo) = q11EdgeS002G020082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P01.l.hi = N3.frac (1550359465643) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1550359465643 : Int) * 2199023255552 = (1550359465643 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P01LogValue.hi) = q11EdgeS002G020082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P01.a.lo = N3.frac (815735433367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815735433367 : Int) * 549755813888 = (815735433367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G020082P01AtanValue.lo = q11EdgeS002G020082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P01.a.hi = N3.frac (101966929171) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (101966929171 : Int) * 68719476736 = (101966929171 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G020082P01AtanValue.hi = q11EdgeS002G020082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P01_exact : edge (q11EdgeS002G020082X - pinnedEdge 1) q11EdgeS002G020082Y = q11EdgeS002G020082P01 := by
  rw [q11EdgeS002G020082P01U_exact]
  exact q11EdgeS002G020082P01AtU_exact

end Li2Lean.P0.Q11Data
end
