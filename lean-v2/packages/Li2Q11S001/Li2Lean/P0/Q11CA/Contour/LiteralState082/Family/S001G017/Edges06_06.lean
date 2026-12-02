/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G017.Coordinates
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
def q11EdgeS001G017082P06U : Rat := ((1755199972526122865289 : Rat) / 1252434383128044805000)
def q11EdgeS001G017082P06LogArgument : Rat := ((3096684629257927163500055413195907241053521 : Rat) / 1568591884041326121709456102087488025000000)
def q11EdgeS001G017082P06AtanArgument : Rat := ((1755199972526122865289 : Rat) / 126323733725000000000)
theorem q11EdgeS001G017082P06U_exact : q11EdgeS001G017082X - pinnedEdge 6 = q11EdgeS001G017082P06U := by
  have hBridge1 : q11EdgeS001G017082X = N3.frac (3007634355654167670289) (1252434383128044805000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007634355654167670289 : Int) * 32 - (32 : Int) * 1252434383128044805000) * (1252434383128044805000 : Int) = (1755199972526122865289 : Int) * 1252434383128044805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G017082X - pinnedEdge 6) = N3.frac (1755199972526122865289) (1252434383128044805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G017082P06U = N3.frac (1755199972526122865289) (1252434383128044805000) := rfl
  have hInt9 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1755199972526122865289 : Int) * 1252434383128044805000 = (1755199972526122865289 : Int) * 1252434383128044805000 := rfl
  have hBridge12 : (q11EdgeS001G017082X - pinnedEdge 6) = q11EdgeS001G017082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G017082P06LogArgument_exact : q11EdgeS001G017082P06U ^ 2 + q11EdgeS001G017082Y ^ 2 = q11EdgeS001G017082P06LogArgument := by
  have hBridge1 : q11EdgeS001G017082P06U = N3.frac (1755199972526122865289) (1252434383128044805000) := rfl
  have hInt2 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1755199972526122865289 : Int) * (1755199972526122865289 : Int) * (1568591884041326121709456102087488025000000 : Int) = (3080726943555702461124430413195907241053521 : Int) * 1252434383128044805000 * 1252434383128044805000 := rfl
  have hBridge6 : (q11EdgeS001G017082P06U * q11EdgeS001G017082P06U) = N3.frac (3080726943555702461124430413195907241053521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06U ^ 2) = (q11EdgeS001G017082P06U * q11EdgeS001G017082P06U) := pow_two q11EdgeS001G017082P06U
  have hBridge8 : (q11EdgeS001G017082P06U ^ 2) = N3.frac (3080726943555702461124430413195907241053521) (1568591884041326121709456102087488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt10 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25264746745000000 : Int) * (25264746745000000 : Int) * (62743675361653044868378244083499521 : Int) = (638307428088988095025000000000000 : Int) * 250486876625608961 * 250486876625608961 := rfl
  have hBridge14 : (q11EdgeS001G017082Y * q11EdgeS001G017082Y) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G017082Y ^ 2) = (q11EdgeS001G017082Y * q11EdgeS001G017082Y) := pow_two q11EdgeS001G017082Y
  have hBridge16 : (q11EdgeS001G017082Y ^ 2) = N3.frac (638307428088988095025000000000000) (62743675361653044868378244083499521) := hBridge15.trans hBridge14
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62743675361653044868378244083499521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3080726943555702461124430413195907241053521 : Int) * 62743675361653044868378244083499521 + (638307428088988095025000000000000 : Int) * 1568591884041326121709456102087488025000000) * (1568591884041326121709456102087488025000000 : Int) = (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 * 62743675361653044868378244083499521 := rfl
  have hBridge21 : ((q11EdgeS001G017082P06U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G017082P06LogArgument = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := rfl
  have hInt23 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 = (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 := rfl
  have hBridge26 : ((q11EdgeS001G017082P06U ^ 2) + (q11EdgeS001G017082Y ^ 2)) = q11EdgeS001G017082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G017082P06AtanArgument_exact : q11EdgeS001G017082P06U / q11EdgeS001G017082Y = q11EdgeS001G017082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G017082P06U = N3.frac (1755199972526122865289) (1252434383128044805000) := rfl
  have hBridge2 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
  have hInt3 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25264746745000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1755199972526122865289 : Int) * 250486876625608961 * (126323733725000000000 : Int) = (1755199972526122865289 : Int) * 1252434383128044805000 * (25264746745000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G017082P06U / q11EdgeS001G017082Y) = N3.frac (1755199972526122865289) (126323733725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G017082P06AtanArgument = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hInt10 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1755199972526122865289 : Int) * 126323733725000000000 = (1755199972526122865289 : Int) * 126323733725000000000 := rfl
  have hBridge13 : (q11EdgeS001G017082P06U / q11EdgeS001G017082Y) = q11EdgeS001G017082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G017082P06LogK : Int := 1
def q11EdgeS001G017082P06LogDown : Rat := ((1085317599837 : Rat) / 1099511627776)
def q11EdgeS001G017082P06LogUp : Rat := ((542658799919 : Rat) / 549755813888)
def q11EdgeS001G017082P06LogY : Rat := ((-14194027939 : Rat) / 2184829227613)
theorem q11EdgeS001G017082P06LogK_exact : logRed q11EdgeS001G017082P06LogArgument = q11EdgeS001G017082P06LogK := by
  have hBridge1 : q11EdgeS001G017082P06LogArgument = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := rfl
  have hInt2 : (1568591884041326121709456102087488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (297000385328355723746575846380616257088881 : Int) * 3096684629257927163500055413195907241053521 + (-586332581143056521708880957645176282846039 : Int) * 1568591884041326121709456102087488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G017082P06LogArgument.num = (3096684629257927163500055413195907241053521 : Int) ∧ q11EdgeS001G017082P06LogArgument.den = (1568591884041326121709456102087488025000000 : Nat) := N3.canonical hInt2 (297000385328355723746575846380616257088881) (-586332581143056521708880957645176282846039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3096684629257927163500055413195907241053521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3096684629257927163500055413195907241053521 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3096684629257927163500055413195907241053521 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1568591884041326121709456102087488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1568591884041326121709456102087488025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1568591884041326121709456102087488025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3096684629257927163500055413195907241053521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G017082P06LogArgument / pow2z (1 : Int)) = N3.frac (3096684629257927163500055413195907241053521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3137183768082652243418912204174976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3137183768082652243418912204174976049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3096684629257927163500055413195907241053521 : Int) * 3 ≤ (4 : Int) * 3137183768082652243418912204174976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3258681184556827483175482577112182476839437 rfl
  have hBridge42 : (q11EdgeS001G017082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3137183768082652243418912204174976050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3137183768082652243418912204174976049999999 rfl
  have hInt45 : (2 : Int) * 3137183768082652243418912204174976050000000 ≤ (3096684629257927163500055413195907241053521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3015686351608477003662341831237769623160563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G017082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G017082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G017082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3096684629257927163500055413195907241053521 : Int) - (Nat.log2 1568591884041326121709456102087488025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G017082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G017082P06LogDown_exact : rdn (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK) = q11EdgeS001G017082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogArgument = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3096684629257927163500055413195907241053521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK) = N3.frac (3096684629257927163500055413195907241053521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3137183768082652243418912204174976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085317599837 : Int) * 3137183768082652243418912204174976050000000 ≤ (3096684629257927163500055413195907241053521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1242790227035148460619943628903183996199296 rfl
  have hInt18 : (3096684629257927163500055413195907241053521 : Int) * 1099511627776 < ((1085317599837 : Int)+1) * 3137183768082652243418912204174976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894393541047503782798968575271792053800703 rfl
  have hBridge19 : (rdn (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK)) = N3.frac (1085317599837) 1099511627776 := root129_rdn_cert (1085317599837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P06LogDown = N3.frac (1085317599837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085317599837 : Int) * 1099511627776 = (1085317599837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK)) = q11EdgeS001G017082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P06LogUp_exact : rup (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK) = q11EdgeS001G017082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G017082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G017082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G017082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogArgument = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := rfl
  have hInt10 : (1568591884041326121709456102087488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3137183768082652243418912204174976050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3096684629257927163500055413195907241053521 : Int) * 1 * (3137183768082652243418912204174976050000000 : Int) = (3096684629257927163500055413195907241053521 : Int) * 1568591884041326121709456102087488025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK) = N3.frac (3096684629257927163500055413195907241053521) (3137183768082652243418912204174976050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3137183768082652243418912204174976050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085317599838 : Int)-1) * 3137183768082652243418912204174976050000000 < (3096684629257927163500055413195907241053521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1242790227035148460619943628903183996199295 rfl
  have hInt18 : (3096684629257927163500055413195907241053521 : Int) * 1099511627776 ≤ (1085317599838 : Int) * 3137183768082652243418912204174976050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1894393541047503782798968575271792053800704 rfl
  have hBridge19 : (rup (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK)) = N3.frac (1085317599838) 1099511627776 := root129_rup_cert (1085317599838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G017082P06LogUp = N3.frac (542658799919) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085317599838 : Int) * 549755813888 = (542658799919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G017082P06LogArgument / pow2z q11EdgeS001G017082P06LogK)) = q11EdgeS001G017082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G017082P06LogY_exact : logCoordinate q11EdgeS001G017082P06LogDown = q11EdgeS001G017082P06LogY := by
  have hBridge1 : q11EdgeS001G017082P06LogDown = N3.frac (1085317599837) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085317599837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-14194027939 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G017082P06LogDown - (1 : Rat)) = N3.frac (-14194027939) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085317599837 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2184829227613 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G017082P06LogDown + (1 : Rat)) = N3.frac (2184829227613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14194027939 : Int) * 1099511627776 * (2184829227613 : Int) = (-14194027939 : Int) * 1099511627776 * (2184829227613 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G017082P06LogDown - (1 : Rat)) / (q11EdgeS001G017082P06LogDown + (1 : Rat))) = N3.frac (-14194027939) (2184829227613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G017082P06LogDown = ((q11EdgeS001G017082P06LogDown - (1 : Rat)) / (q11EdgeS001G017082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G017082P06LogDown = N3.frac (-14194027939) (2184829227613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt23 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14194027939 : Int) * 2184829227613 = (-14194027939 : Int) * 2184829227613 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G017082P06LogDown = q11EdgeS001G017082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G017082P06LogH0 : Rat := ((1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676 : Rat) / 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255)
def q11EdgeS001G017082P06LogH1 : Rat := ((85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701 : Rat) / 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895)
def q11EdgeS001G017082P06LogH2 : Rat := ((10768451822282666685719015503486766804552791494190088630433203517559469485216 : Rat) / 53840635908851579946730110350231517133496943031932315921730364326543099066455)
def q11EdgeS001G017082P06LogH3 : Rat := ((2255897896513073467231218059890048984693676053003295 : Rat) / 15790766893406974191110955702767317331681797250431173)
def q11EdgeS001G017082P06LogH4 : Rat := ((52510079526014397791744948 : Rat) / 472574396629369798006099131)
def q11EdgeS001G017082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P06LogP1 : Rat := ((201470429133112587721 : Rat) / 4773478753832018161677769)
def q11EdgeS001G017082P06LogP2 : Rat := ((40590333815080541324618965627780919973841 : Rat) / 22786099413285677043450152529245768155384988817361)
def q11EdgeS001G017082P06LogP3 : Rat := ((8177751972380567700807792416318783864172686592376991137806361 : Rat) / 108768961432023393831778000707538418451508975822085486710566392578874947609)
def q11EdgeS001G017082P06LogP4 : Rat := ((1647575199219670852729378671928248536450741566868466627383068472332157828124293281 : Rat) / 519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321)
def q11EdgeS001G017082P06LogP5 : Rat := ((331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601 : Rat) / 2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849)
def q11EdgeS001G017082P06LogP6 : Rat := ((66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321 : Rat) / 11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881)
theorem q11EdgeS001G017082P06LogH6_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 6 0 = q11EdgeS001G017082P06LogH6 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G017082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G017082P06LogH5_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 5 1 = q11EdgeS001G017082P06LogH5 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4773478753832018161677769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH6)) = q11EdgeS001G017082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 5 0 q11EdgeS001G017082P06LogH6 q11EdgeS001G017082P06LogH5 q11EdgeS001G017082P06LogH6_exact hBridge32
theorem q11EdgeS001G017082P06LogH4_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 4 2 = q11EdgeS001G017082P06LogH4 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH4 = N3.frac (52510079526014397791744948) (472574396629369798006099131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52508266292152199778455459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (1 : Int) * (52508266292152199778455459 : Int) = (201470429133112587721 : Int) * 4773478753832018161677769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH5) = N3.frac (201470429133112587721) (52508266292152199778455459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52508266292152199778455459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472574396629369798006099131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52508266292152199778455459 + (201470429133112587721 : Int) * 9) * (472574396629369798006099131 : Int) = (52510079526014397791744948 : Int) * 9 * 52508266292152199778455459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH5)) = N3.frac (52510079526014397791744948) (472574396629369798006099131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472574396629369798006099131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472574396629369798006099131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52510079526014397791744948 : Int) * 472574396629369798006099131 = (52510079526014397791744948 : Int) * 472574396629369798006099131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH5)) = q11EdgeS001G017082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 4 1 q11EdgeS001G017082P06LogH5 q11EdgeS001G017082P06LogH4 q11EdgeS001G017082P06LogH5_exact hBridge32
theorem q11EdgeS001G017082P06LogH3_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 3 3 = q11EdgeS001G017082P06LogH3 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH3 = N3.frac (2255897896513073467231218059890048984693676053003295) (15790766893406974191110955702767317331681797250431173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH4 = N3.frac (52510079526014397791744948) (472574396629369798006099131) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472574396629369798006099131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2255823841915282027301565100395331047383113892918739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (52510079526014397791744948 : Int) * (2255823841915282027301565100395331047383113892918739 : Int) = (10579228255919989950422784959705330080308583508 : Int) * 4773478753832018161677769 * 472574396629369798006099131 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH4) = N3.frac (10579228255919989950422784959705330080308583508) (2255823841915282027301565100395331047383113892918739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2255823841915282027301565100395331047383113892918739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15790766893406974191110955702767317331681797250431173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2255823841915282027301565100395331047383113892918739 + (10579228255919989950422784959705330080308583508 : Int) * 7) * (15790766893406974191110955702767317331681797250431173 : Int) = (2255897896513073467231218059890048984693676053003295 : Int) * 7 * 2255823841915282027301565100395331047383113892918739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH4)) = N3.frac (2255897896513073467231218059890048984693676053003295) (15790766893406974191110955702767317331681797250431173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15790766893406974191110955702767317331681797250431173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15790766893406974191110955702767317331681797250431173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2255897896513073467231218059890048984693676053003295 : Int) * 15790766893406974191110955702767317331681797250431173 = (2255897896513073467231218059890048984693676053003295 : Int) * 15790766893406974191110955702767317331681797250431173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH4)) = q11EdgeS001G017082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 3 2 q11EdgeS001G017082P06LogH4 q11EdgeS001G017082P06LogH3 q11EdgeS001G017082P06LogH4_exact hBridge32
theorem q11EdgeS001G017082P06LogH2_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 2 4 = q11EdgeS001G017082P06LogH2 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH2 = N3.frac (10768451822282666685719015503486766804552791494190088630433203517559469485216) (53840635908851579946730110350231517133496943031932315921730364326543099066455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH3 = N3.frac (2255897896513073467231218059890048984693676053003295) (15790766893406974191110955702767317331681797250431173) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15790766893406974191110955702767317331681797250431173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10768127181770315989346022070046303426699388606386463184346072865308619813291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (2255897896513073467231218059890048984693676053003295 : Int) * (10768127181770315989346022070046303426699388606386463184346072865308619813291 : Int) = (64928102470139274598686688092675570680577560725089217426130450169934385 : Int) * 4773478753832018161677769 * 15790766893406974191110955702767317331681797250431173 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH3) = N3.frac (64928102470139274598686688092675570680577560725089217426130450169934385) (10768127181770315989346022070046303426699388606386463184346072865308619813291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10768127181770315989346022070046303426699388606386463184346072865308619813291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53840635908851579946730110350231517133496943031932315921730364326543099066455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10768127181770315989346022070046303426699388606386463184346072865308619813291 + (64928102470139274598686688092675570680577560725089217426130450169934385 : Int) * 5) * (53840635908851579946730110350231517133496943031932315921730364326543099066455 : Int) = (10768451822282666685719015503486766804552791494190088630433203517559469485216 : Int) * 5 * 10768127181770315989346022070046303426699388606386463184346072865308619813291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH3)) = N3.frac (10768451822282666685719015503486766804552791494190088630433203517559469485216) (53840635908851579946730110350231517133496943031932315921730364326543099066455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53840635908851579946730110350231517133496943031932315921730364326543099066455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53840635908851579946730110350231517133496943031932315921730364326543099066455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10768451822282666685719015503486766804552791494190088630433203517559469485216 : Int) * 53840635908851579946730110350231517133496943031932315921730364326543099066455 = (10768451822282666685719015503486766804552791494190088630433203517559469485216 : Int) * 53840635908851579946730110350231517133496943031932315921730364326543099066455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH3)) = q11EdgeS001G017082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 2 3 q11EdgeS001G017082P06LogH3 q11EdgeS001G017082P06LogH2 q11EdgeS001G017082P06LogH3_exact hBridge32
theorem q11EdgeS001G017082P06LogH1_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 1 5 = q11EdgeS001G017082P06LogH1 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH1 = N3.frac (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701) (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH2 = N3.frac (10768451822282666685719015503486766804552791494190088630433203517559469485216) (53840635908851579946730110350231517133496943031932315921730364326543099066455) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53840635908851579946730110350231517133496943031932315921730364326543099066455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (10768451822282666685719015503486766804552791494190088630433203517559469485216 : Int) * (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) = (2169524609734537104248781998605706693101851283115732483867200803194319903661057323349037512632736 : Int) * 4773478753832018161677769 * 53840635908851579946730110350231517133496943031932315921730364326543099066455 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH2) = N3.frac (2169524609734537104248781998605706693101851283115732483867200803194319903661057323349037512632736) (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 + (2169524609734537104248781998605706693101851283115732483867200803194319903661057323349037512632736 : Int) * 3) * (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) = (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701 : Int) * 3 * 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH2)) = N3.frac (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701) (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701 : Int) * 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 = (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701 : Int) * 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH2)) = q11EdgeS001G017082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 1 4 q11EdgeS001G017082P06LogH2 q11EdgeS001G017082P06LogH1 q11EdgeS001G017082P06LogH2_exact hBridge32
theorem q11EdgeS001G017082P06LogH0_exact : hsum (q11EdgeS001G017082P06LogY ^ 2) 0 6 = q11EdgeS001G017082P06LogH0 := by
  have hBridge1 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt2 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge6 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge8 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G017082P06LogH0 = N3.frac (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676) (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G017082P06LogH1 = N3.frac (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701) (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895) := rfl
  have hInt19 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (201470429133112587721 : Int) * (85671213392512484009984856352233547884541480226282613653506095353863690595664573591444847570988345701 : Int) * (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) = (17260216126543952449222617325154587031558886706544257014497361724747306968831178232262667464449892249807435670793035737421 : Int) * 4773478753832018161677769 * 257007131603708248418641822710704826533545135124998493763066684459181488827282737602364495600427138895 := rfl
  have hBridge23 : ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH1) = N3.frac (17260216126543952449222617325154587031558886706544257014497361724747306968831178232262667464449892249807435670793035737421) (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 + (17260216126543952449222617325154587031558886706544257014497361724747306968831178232262667464449892249807435670793035737421 : Int) * 1) * (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) = (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676 : Int) * 1 * 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH1)) = N3.frac (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676) (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676 : Int) * 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 = (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676 : Int) * 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G017082P06LogY ^ 2) * q11EdgeS001G017082P06LogH1)) = q11EdgeS001G017082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 0 5 q11EdgeS001G017082P06LogH1 q11EdgeS001G017082P06LogH0 q11EdgeS001G017082P06LogH1_exact hBridge32
theorem q11EdgeS001G017082P06LogP0_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P06LogP0 := by
  have hBridge1 : q11EdgeS001G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G017082P06LogP1_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P06LogP1 := by
  have hBridge1 : q11EdgeS001G017082P06LogP1 = N3.frac (201470429133112587721) (4773478753832018161677769) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (201470429133112587721 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 1 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP0 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201470429133112587721 : Int) * 4773478753832018161677769 = (201470429133112587721 : Int) * 4773478753832018161677769 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP0 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 0 q11EdgeS001G017082P06LogP0 q11EdgeS001G017082P06LogP1 q11EdgeS001G017082P06LogP0_exact hBridge19
theorem q11EdgeS001G017082P06LogP2_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P06LogP2 := by
  have hBridge1 : q11EdgeS001G017082P06LogP2 = N3.frac (40590333815080541324618965627780919973841) (22786099413285677043450152529245768155384988817361) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP1 = N3.frac (201470429133112587721) (4773478753832018161677769) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22786099413285677043450152529245768155384988817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201470429133112587721 : Int) * (201470429133112587721 : Int) * (22786099413285677043450152529245768155384988817361 : Int) = (40590333815080541324618965627780919973841 : Int) * 4773478753832018161677769 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP1 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (40590333815080541324618965627780919973841) (22786099413285677043450152529245768155384988817361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22786099413285677043450152529245768155384988817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22786099413285677043450152529245768155384988817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40590333815080541324618965627780919973841 : Int) * 22786099413285677043450152529245768155384988817361 = (40590333815080541324618965627780919973841 : Int) * 22786099413285677043450152529245768155384988817361 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP1 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 1 q11EdgeS001G017082P06LogP1 q11EdgeS001G017082P06LogP2 q11EdgeS001G017082P06LogP1_exact hBridge19
theorem q11EdgeS001G017082P06LogP3_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P06LogP3 := by
  have hBridge1 : q11EdgeS001G017082P06LogP3 = N3.frac (8177751972380567700807792416318783864172686592376991137806361) (108768961432023393831778000707538418451508975822085486710566392578874947609) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP2 = N3.frac (40590333815080541324618965627780919973841) (22786099413285677043450152529245768155384988817361) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (22786099413285677043450152529245768155384988817361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108768961432023393831778000707538418451508975822085486710566392578874947609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40590333815080541324618965627780919973841 : Int) * (201470429133112587721 : Int) * (108768961432023393831778000707538418451508975822085486710566392578874947609 : Int) = (8177751972380567700807792416318783864172686592376991137806361 : Int) * 22786099413285677043450152529245768155384988817361 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP2 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (8177751972380567700807792416318783864172686592376991137806361) (108768961432023393831778000707538418451508975822085486710566392578874947609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108768961432023393831778000707538418451508975822085486710566392578874947609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108768961432023393831778000707538418451508975822085486710566392578874947609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8177751972380567700807792416318783864172686592376991137806361 : Int) * 108768961432023393831778000707538418451508975822085486710566392578874947609 = (8177751972380567700807792416318783864172686592376991137806361 : Int) * 108768961432023393831778000707538418451508975822085486710566392578874947609 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP2 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 2 q11EdgeS001G017082P06LogP2 q11EdgeS001G017082P06LogP3 q11EdgeS001G017082P06LogP2_exact hBridge19
theorem q11EdgeS001G017082P06LogP4_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P06LogP4 := by
  have hBridge1 : q11EdgeS001G017082P06LogP4 = N3.frac (1647575199219670852729378671928248536450741566868466627383068472332157828124293281) (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP3 = N3.frac (8177751972380567700807792416318783864172686592376991137806361) (108768961432023393831778000707538418451508975822085486710566392578874947609) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (108768961432023393831778000707538418451508975822085486710566392578874947609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8177751972380567700807792416318783864172686592376991137806361 : Int) * (201470429133112587721 : Int) * (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 : Int) = (1647575199219670852729378671928248536450741566868466627383068472332157828124293281 : Int) * 108768961432023393831778000707538418451508975822085486710566392578874947609 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP3 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (1647575199219670852729378671928248536450741566868466627383068472332157828124293281) (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1647575199219670852729378671928248536450741566868466627383068472332157828124293281 : Int) * 519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 = (1647575199219670852729378671928248536450741566868466627383068472332157828124293281 : Int) * 519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP3 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 3 q11EdgeS001G017082P06LogP3 q11EdgeS001G017082P06LogP4 q11EdgeS001G017082P06LogP3_exact hBridge19
theorem q11EdgeS001G017082P06LogP5_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P06LogP5 := by
  have hBridge1 : q11EdgeS001G017082P06LogP5 = N3.frac (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601) (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP4 = N3.frac (1647575199219670852729378671928248536450741566868466627383068472332157828124293281) (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1647575199219670852729378671928248536450741566868466627383068472332157828124293281 : Int) * (201470429133112587721 : Int) * (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 : Int) = (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601 : Int) * 519206326472137875593215803455969346532414414393936351036498352442790886519763106267403021415004321 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP4 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601) (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601 : Int) * 2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 = (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601 : Int) * 2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP4 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 4 q11EdgeS001G017082P06LogP4 q11EdgeS001G017082P06LogP5 q11EdgeS001G017082P06LogP4_exact hBridge19
theorem q11EdgeS001G017082P06LogP6_exact : (q11EdgeS001G017082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P06LogP6 := by
  have hBridge1 : q11EdgeS001G017082P06LogP6 = N3.frac (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321) (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881) := rfl
  have hBridge2 : q11EdgeS001G017082P06LogP5 = N3.frac (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601) (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849) := rfl
  have hBridge3 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hInt4 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge8 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge10 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge9.trans hBridge8
  have hInt11 : (2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (331937682415860550171256229069520780598228504371311360806329703663424190821373452990299379258243402601 : Int) * (201470429133112587721 : Int) * (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 : Int) = (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321 : Int) * 2478420368269920688913588634417102259362285774967212599690937250474969594608760485307260385410392678591998704386899744639849 * 4773478753832018161677769 := rfl
  have hBridge15 : (q11EdgeS001G017082P06LogP5 * (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321) (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321 : Int) * 11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 = (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321 : Int) * 11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 := rfl
  have hBridge19 : (q11EdgeS001G017082P06LogP5 * (q11EdgeS001G017082P06LogY ^ 2)) = q11EdgeS001G017082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06LogY ^ 2) 5 q11EdgeS001G017082P06LogP5 q11EdgeS001G017082P06LogP6 q11EdgeS001G017082P06LogP5_exact hBridge19
def q11EdgeS001G017082P06LogPositive : QI := ⟨((747836942499 : Rat) / 1099511627776), ((747836942501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P06LogPositive_exact : logPos q11EdgeS001G017082P06LogArgument q11EdgeS001G017082P06LogK = q11EdgeS001G017082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G017082P06LogArgument q11EdgeS001G017082P06LogK q11EdgeS001G017082P06LogDown q11EdgeS001G017082P06LogUp q11EdgeS001G017082P06LogY q11EdgeS001G017082P06LogH0 q11EdgeS001G017082P06LogP6 q11EdgeS001G017082P06LogPositive
    q11EdgeS001G017082P06LogDown_exact q11EdgeS001G017082P06LogUp_exact q11EdgeS001G017082P06LogY_exact q11EdgeS001G017082P06LogH0_exact q11EdgeS001G017082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06LogDown = N3.frac (1085317599837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P06LogUp = N3.frac (542658799919) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G017082P06LogY = N3.frac (-14194027939) (2184829227613) := rfl
  have hBridge7 : q11EdgeS001G017082P06LogH0 = N3.frac (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676) (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255) := rfl
  have hBridge8 : q11EdgeS001G017082P06LogP6 = N3.frac (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321) (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085317599837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085317599836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G017082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2184829227613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2184829227612 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14194027939 : Int) * 1 < (0 : Int) * 2184829227613 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14194027938 rfl
  have hBridge16 : q11EdgeS001G017082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G017082P06LogY) = N3.frac (14194027939) (2184829227613) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14194027939) (2184829227613))
  have hInt18 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14194027939 : Int) * (1226835342509737284964675596653790772971363017495476781104028436346834696638305271405326153445608825795289166107186166632462676 : Int) * (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) = (-17413735128135845402338610046975401141815932717242143237116366890957454778298694399938177215414372790203318318309412317855484767518704764 : Int) * 2184829227613 * 1226818082293610741012226374036465618384331458608770236847013938985109949331336440227093890778144375903039358671515373596725255 := rfl
  have hBridge22 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0) = N3.frac (-17413735128135845402338610046975401141815932717242143237116366890957454778298694399938177215414372790203318318309412317855484767518704764) (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17413735128135845402338610046975401141815932717242143237116366890957454778298694399938177215414372790203318318309412317855484767518704764 : Int) * (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) = (-34827470256271690804677220093950802283631865434484286474232733781914909556597388799876354430828745580406636636618824635710969535037409528 : Int) * 1 * 2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) = N3.frac (-34827470256271690804677220093950802283631865434484286474232733781914909556597388799876354430828745580406636636618824635710969535037409528) (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25848030676983281052315268881612244838076074780614440969819619742407843893319640743695484463544898463627675145448828612866037056854835554734585371200311103735053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14194027939 : Int) * (66875627321774265315665692625933288856324228530530561799553846783649387304705459603110465580463895992007958670095132062321 : Int) * (25848030676983281052315268881612244838076074780614440969819619742407843893319640743695484463544898463627675145448828612866037056854835554734585371200311103735053 : Int) = (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 2184829227613 * 11830686971000992536196816657159995153816659260263927640728980461703142014172448952234642207038299927829186482083589089294436166528518425322494816881 := rfl
  have hBridge32 : ((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) = N3.frac (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419) (25848030676983281052315268881612244838076074780614440969819619742407843893319640743695484463544898463627675145448828612866037056854835554734585371200311103735053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2184829227613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14194027939 : Int) * (-14194027939 : Int) * (4773478753832018161677769 : Int) = (201470429133112587721 : Int) * 2184829227613 * 2184829227613 := rfl
  have hBridge37 : (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) = N3.frac (201470429133112587721) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G017082P06LogY ^ 2) = (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogY) := pow_two q11EdgeS001G017082P06LogY
  have hBridge39 : (q11EdgeS001G017082P06LogY ^ 2) = N3.frac (201470429133112587721) (4773478753832018161677769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4773478753832018161677769 - (201470429133112587721 : Int) * 1) * (4773478753832018161677769 : Int) = (4773277283402885049090048 : Int) * 1 * 4773478753832018161677769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2)) = N3.frac (4773277283402885049090048) (4773478753832018161677769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25848030676983281052315268881612244838076074780614440969819619742407843893319640743695484463544898463627675145448828612866037056854835554734585371200311103735053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4773478753832018161677769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25846939729667645227942238525889235587471578973700008557999733095423489006494919107765421082996135606392582776146271388479404155975813730872258390420023437950976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4773277283402885049090048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 4773478753832018161677769 * (25846939729667645227942238525889235587471578973700008557999733095423489006494919107765421082996135606392582776146271388479404155975813730872258390420023437950976 : Int) = (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 25848030676983281052315268881612244838076074780614440969819619742407843893319640743695484463544898463627675145448828612866037056854835554734585371200311103735053 * (4773277283402885049090048 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))) = N3.frac (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419) (25846939729667645227942238525889235587471578973700008557999733095423489006494919107765421082996135606392582776146271388479404155975813730872258390420023437950976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25846939729667645227942238525889235587471578973700008557999733095423489006494919107765421082996135606392582776146271388479404155975813730872258390420023437950976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * (12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 : Int) = (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 1 * 25846939729667645227942238525889235587471578973700008557999733095423489006494919107765421082996135606392582776146271388479404155975813730872258390420023437950976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2)))) = N3.frac (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419) (12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G017082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G017082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G017082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G017082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542658799919 : Int) * 1099511627776 - (1085317599837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085317599837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085317599837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085317599837 : Int) = (1 : Int) * 1099511627776 * (1085317599837 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) / q11EdgeS001G017082P06LogDown) = N3.frac (1) (1085317599837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34827470256271690804677220093950802283631865434484286474232733781914909556597388799876354430828745580406636636618824635710969535037409528 : Int) * 12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 - (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315) * (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) = (-27706862102108552842974328751763442022896790367054517976101651246300344879998393864528950273569701487197951428704671906995352829578631283313070026814428179955359 : Int) * 2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 * 12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) = N3.frac (-27706862102108552842974328751763442022896790367054517976101651246300344879998393864528950273569701487197951428704671906995352829578631283313070026814428179955359) (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G017082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27706862102108552842974328751763442022896790367054517976101651246300344879998393864528950273569701487197951428704671906995352829578631283313070026814428179955359 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) * (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Int) = (138315309846396772260429292011513755895817521847411343080293419980229258555411991436244595790452171072732591195561865597218085143806515801423471581175351076147752707413800901009 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogK : Rat) * L2.lo)) = N3.frac (138315309846396772260429292011513755895817521847411343080293419980229258555411991436244595790452171072732591195561865597218085143806515801423471581175351076147752707413800901009) (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34827470256271690804677220093950802283631865434484286474232733781914909556597388799876354430828745580406636636618824635710969535037409528 : Int) * 12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 + (949234522643415664941757495516283377976823456604971708676233418982044691783221199772385799752402392291351086073687588280478963186419 : Int) * 2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315) * (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) = (-27706862102108552842974328438516049550569620936274544455728136513948604200357730001371922009494953198734955503817357988702563373432772878996165894256370328437089 : Int) * 2680388003159211426770623130575598814111069313693577156118244536758282479705465360518402487704444160345637411385425807479588372627820466315 * 12923469864833822613971119262944617793735789486850004278999866547711744503247459553882710541498067803196291388073135694239702077987906865436129195210011718975488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) = N3.frac (-27706862102108552842974328438516049550569620936274544455728136513948604200357730001371922009494953198734955503817357988702563373432772878996165894256370328437089) (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085317599837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27706862102108552842974328438516049550569620936274544455728136513948604200357730001371922009494953198734955503817357988702563373432772878996165894256370328437089 : Int) * 1085317599837 + (1 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) * (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) = (-27706862100143807658691097247624644709718278504321746416022011056748724248262584511031270073770172263762261354263405094720781716829598607341194078562308310860129 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 * 1085317599837 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) / q11EdgeS001G017082P06LogDown)) = N3.frac (-27706862100143807658691097247624644709718278504321746416022011056748724248262584511031270073770172263762261354263405094720781716829598607341194078562308310860129) (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G017082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27706862100143807658691097247624644709718278504321746416022011056748724248262584511031270073770172263762261354263405094720781716829598607341194078562308310860129 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520) * (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Int) = (138315309846584144962686029151390729815159920161040363150946004576375066902901423516882538871624671687835963513237308102082011000566645736260948959173715000354695391321276556911 : Int) * 2132372527697580731305234678385861935966405265330250706034977980372437843035830826390647239347181187527388079032067389549550842868004632796961317209651933630955520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) / q11EdgeS001G017082P06LogDown)) + ((q11EdgeS001G017082P06LogK : Rat) * L2.hi)) = N3.frac (138315309846584144962686029151390729815159920161040363150946004576375066902901423516882538871624671687835963513237308102082011000566645736260948959173715000354695391321276556911) (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (747836942499 : Int) * 203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 ≤ (138315309846396772260429292011513755895817521847411343080293419980229258555411991436244595790452171072732591195561865597218085143806515801423471581175351076147752707413800901009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45496509720048174092260369221440415571617891572944147331961787726159397282337001338971005967136988115852771277834872886654837056871821838204243698865083964859291875581030825984 rfl
  have hInt115 : (138315309846396772260429292011513755895817521847411343080293419980229258555411991436244595790452171072732591195561865597218085143806515801423471581175351076147752707413800901009 : Int) * 1099511627776 < ((747836942499 : Int)+1) * 203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157862381547497595723683794900746429823127483614953602190722116957186191691264418719341146833154186536951420219211348803480245461515460800055769615348853187140708124418969174015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogK : Rat) * L2.lo))) = N3.frac (747836942499) 1099511627776 := root129_rdn_cert (747836942499 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((747836942501 : Int)-1) * 203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 < (138315309846584144962686029151390729815159920161040363150946004576375066902901423516882538871624671687835963513237308102082011000566645736260948959173715000354695391321276556911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48156083311595245605002399536512471486873740060044213699099195030247918248754870969071903127515960977352144764822567344625632768904101092501797354261787076302090471482312359935 rfl
  have hInt119 : (138315309846584144962686029151390729815159920161040363150946004576375066902901423516882538871624671687835963513237308102082011000566645736260948959173715000354695391321276556911 : Int) * 1099511627776 ≤ (747836942501 : Int) * 203358891267545769815944164122186845394745375187897749522683904683345588973601420058312152800291174652804191497046221690135082518387282638260013314213937152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155202807955950524210941764585674373907871635127853535823584709653097670724846549089240249672775213675452046732223654345509449749483181545758215959952150075697909528517687640064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) / q11EdgeS001G017082P06LogDown)) + ((q11EdgeS001G017082P06LogK : Rat) * L2.hi))) = N3.frac (747836942501) 1099511627776 := root129_rup_cert (747836942501 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G017082P06LogPositive.lo = N3.frac (747836942499) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G017082P06LogPositive.hi = N3.frac (747836942501) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (747836942499 : Int) * 1099511627776 = (747836942499 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogK : Rat) * L2.lo))) = q11EdgeS001G017082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (747836942501 : Int) * 1099511627776 = (747836942501 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G017082P06LogY * q11EdgeS001G017082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G017082P06LogY) * q11EdgeS001G017082P06LogP6) / ((1 : Rat) - (q11EdgeS001G017082P06LogY ^ 2))))) + ((q11EdgeS001G017082P06LogUp - q11EdgeS001G017082P06LogDown) / q11EdgeS001G017082P06LogDown)) + ((q11EdgeS001G017082P06LogK : Rat) * L2.hi))) = q11EdgeS001G017082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G017082P06LogValue : QI := ⟨((747836942499 : Rat) / 1099511627776), ((747836942501 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G017082P06LogValue_exact : logI q11EdgeS001G017082P06LogArgument = q11EdgeS001G017082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G017082P06LogArgument q11EdgeS001G017082P06LogK q11EdgeS001G017082P06LogPositive q11EdgeS001G017082P06LogValue q11EdgeS001G017082P06LogK_exact q11EdgeS001G017082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06LogArgument = N3.frac (3096684629257927163500055413195907241053521) (1568591884041326121709456102087488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1568591884041326121709456102087488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1568591884041326121709456102087488024999999 rfl
  have hInt7 : (0 : Int) * 1568591884041326121709456102087488025000000 < (3096684629257927163500055413195907241053521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3096684629257927163500055413195907241053520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G017082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P06LogPositive.lo = N3.frac (747836942499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G017082P06LogPositive.hi = N3.frac (747836942501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G017082P06LogValue.lo = N3.frac (747836942499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G017082P06LogValue.hi = N3.frac (747836942501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747836942499 : Int) * 1099511627776 = (747836942499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G017082P06LogPositive.lo = q11EdgeS001G017082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (747836942501 : Int) * 1099511627776 = (747836942501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G017082P06LogPositive.hi = q11EdgeS001G017082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G017082P06AtanMagnitude : Rat := ((1755199972526122865289 : Rat) / 126323733725000000000)
def q11EdgeS001G017082P06AtanReduced : Rat := ((126323733725000000000 : Rat) / 1755199972526122865289)
def q11EdgeS001G017082P06AtanRatio : Rat := ((126323733725000000000 : Rat) / 1755199972526122865289)
def q11EdgeS001G017082P06AtanDown : Rat := ((79133099515 : Rat) / 1099511627776)
def q11EdgeS001G017082P06AtanUp : Rat := ((19783274879 : Rat) / 274877906944)
def q11EdgeS001G017082P06AtanIndex : Nat := 0
theorem q11EdgeS001G017082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G017082P06AtanArgument = q11EdgeS001G017082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G017082P06AtanArgument = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (0 : Int) * 126323733725000000000 ≤ (1755199972526122865289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755199972526122865289 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G017082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G017082P06AtanMagnitude = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1755199972526122865289 : Int) * 126323733725000000000 = (1755199972526122865289 : Int) * 126323733725000000000 := rfl
  have hBridge11 : q11EdgeS001G017082P06AtanArgument = q11EdgeS001G017082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G017082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G017082P06AtanMagnitude = q11EdgeS001G017082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G017082P06AtanMagnitude = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt5 : (1 : Int) * 126323733725000000000 < (1755199972526122865289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628876238801122865288 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (126323733725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 126323733725000000000 * (1755199972526122865289 : Int) = (126323733725000000000 : Int) * 1 * (1755199972526122865289 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G017082P06AtanMagnitude) = N3.frac (126323733725000000000) (1755199972526122865289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G017082P06AtanReduced = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hInt14 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (126323733725000000000 : Int) * 1755199972526122865289 = (126323733725000000000 : Int) * 1755199972526122865289 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G017082P06AtanMagnitude) = q11EdgeS001G017082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G017082P06AtanIndex_exact : atIdx q11EdgeS001G017082P06AtanReduced = q11EdgeS001G017082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G017082P06AtanReduced = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1755199972526122865289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1755199972526122865288 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (126323733725000000000 : Int) * 8 < (1 : Int) * 1755199972526122865289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744610102726122865288 rfl
  have hBridge13 : q11EdgeS001G017082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G017082P06AtanIndex]
theorem q11EdgeS001G017082P06AtanRatio_exact : (q11EdgeS001G017082P06AtanReduced - (q11EdgeS001G017082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G017082P06AtanReduced * ((q11EdgeS001G017082P06AtanIndex : Rat) / 4)) = q11EdgeS001G017082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G017082P06AtanReduced = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G017082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G017082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G017082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((126323733725000000000 : Int) * 1 - (0 : Int) * 1755199972526122865289) * (1755199972526122865289 : Int) = (126323733725000000000 : Int) * 1755199972526122865289 * 1 := rfl
  have hBridge16 : (q11EdgeS001G017082P06AtanReduced - ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (126323733725000000000) (1755199972526122865289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126323733725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1755199972526122865289 * 1 := rfl
  have hBridge22 : (q11EdgeS001G017082P06AtanReduced * ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G017082P06AtanReduced * ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (126323733725000000000 : Int) * 1 * (1755199972526122865289 : Int) = (126323733725000000000 : Int) * 1755199972526122865289 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P06AtanReduced - ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P06AtanReduced * ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (126323733725000000000) (1755199972526122865289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G017082P06AtanRatio = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hInt35 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1755199972526122865289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (126323733725000000000 : Int) * 1755199972526122865289 = (126323733725000000000 : Int) * 1755199972526122865289 := rfl
  have hBridge38 : ((q11EdgeS001G017082P06AtanReduced - ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G017082P06AtanReduced * ((q11EdgeS001G017082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G017082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G017082P06AtanDown_exact : rdn q11EdgeS001G017082P06AtanRatio = q11EdgeS001G017082P06AtanDown := by
  have hBridge1 : q11EdgeS001G017082P06AtanRatio = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hInt2 : 0 < (1755199972526122865289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (79133099515 : Int) * 1755199972526122865289 ≤ (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81791309568623765165 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 < ((79133099515 : Int)+1) * 1755199972526122865289 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1673408662957499100123 rfl
  have hBridge5 : (rdn q11EdgeS001G017082P06AtanRatio) = N3.frac (79133099515) 1099511627776 := root129_rdn_cert (79133099515 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79133099515 : Int) * 1099511627776 = (79133099515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G017082P06AtanRatio) = q11EdgeS001G017082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G017082P06AtanUp_exact : rup q11EdgeS001G017082P06AtanRatio = q11EdgeS001G017082P06AtanUp := by
  have hBridge1 : q11EdgeS001G017082P06AtanRatio = N3.frac (126323733725000000000) (1755199972526122865289) := rfl
  have hInt2 : 0 < (1755199972526122865289 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((79133099516 : Int)-1) * 1755199972526122865289 < (126323733725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81791309568623765164 rfl
  have hInt4 : (126323733725000000000 : Int) * 1099511627776 ≤ (79133099516 : Int) * 1755199972526122865289 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1673408662957499100124 rfl
  have hBridge5 : (rup q11EdgeS001G017082P06AtanRatio) = N3.frac (79133099516) 1099511627776 := root129_rup_cert (79133099516 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G017082P06AtanUp = N3.frac (19783274879) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79133099516 : Int) * 274877906944 = (19783274879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G017082P06AtanRatio) = q11EdgeS001G017082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G017082P06AtanH0 : Rat := ((1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G017082P06AtanH1 : Rat := ((491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G017082P06AtanH2 : Rat := ((1219912953481984268195966972505876328169602189265522724338294661368765030893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G017082P06AtanH3 : Rat := ((144108215515660508372057016373527649267641736974799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G017082P06AtanH4 : Rat := ((13241825588811262882650911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G017082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G017082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G017082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G017082P06AtanP1 : Rat := ((6262047438850893235225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G017082P06AtanP2 : Rat := ((39213238126419031452028504504851667180800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G017082P06AtanP3 : Rat := ((245555157378592495071653523753805404626612958366255148811952015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G017082P06AtanP4 : Rat := ((1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G017082P06AtanP5 : Rat := ((9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G017082P06AtanP6 : Rat := ((60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G017082P06AtanH6_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 6 0 = q11EdgeS001G017082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G017082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G017082P06AtanH5_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 5 1 = q11EdgeS001G017082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6262047438850893235225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH6)) = q11EdgeS001G017082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 5 0 q11EdgeS001G017082P06AtanH6 q11EdgeS001G017082P06AtanH5 q11EdgeS001G017082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5cd31cbc4d863bee : q11EdgeS001G017082P06AtanH4 = N3.frac (13241825588811262882650911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanH4_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 4 2 = q11EdgeS001G017082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH4 = N3.frac (13241825588811262882650911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cd31cbc4d863bee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6262047438850893235225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6262047438850893235225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH5) = N3.frac (-6262047438850893235225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6262047438850893235225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13241825588811262882650911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH5)) = N3.frac (13241825588811262882650911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13241825588811262882650911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13241825588811262882650911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH5)) = q11EdgeS001G017082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 4 1 q11EdgeS001G017082P06AtanH5 q11EdgeS001G017082P06AtanH4 q11EdgeS001G017082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ab649d095ce2c6c : q11EdgeS001G017082P06AtanH3 = N3.frac (144108215515660508372057016373527649267641736974799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanH3_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 3 3 = q11EdgeS001G017082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH3 = N3.frac (144108215515660508372057016373527649267641736974799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ab649d095ce2c6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH4 = N3.frac (13241825588811262882650911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5cd31cbc4d863bee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6262047438850893235225 : Int) * (13241825588811262882650911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-82920940014125790015397437912052811185083539975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH4) = N3.frac (-82920940014125790015397437912052811185083539975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-82920940014125790015397437912052811185083539975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144108215515660508372057016373527649267641736974799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH4)) = N3.frac (144108215515660508372057016373527649267641736974799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144108215515660508372057016373527649267641736974799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144108215515660508372057016373527649267641736974799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH4)) = q11EdgeS001G017082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 3 2 q11EdgeS001G017082P06AtanH4 q11EdgeS001G017082P06AtanH3 q11EdgeS001G017082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2ca3ae5265bb4af9 : q11EdgeS001G017082P06AtanH2 = N3.frac (1219912953481984268195966972505876328169602189265522724338294661368765030893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanH2_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 2 4 = q11EdgeS001G017082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH2 = N3.frac (1219912953481984268195966972505876328169602189265522724338294661368765030893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ca3ae5265bb4af9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH3 = N3.frac (144108215515660508372057016373527649267641736974799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ab649d095ce2c6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6262047438850893235225 : Int) * (144108215515660508372057016373527649267641736974799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-902412481887214441051639101793240659768830253856242727995687225404094775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH3) = N3.frac (-902412481887214441051639101793240659768830253856242727995687225404094775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-902412481887214441051639101793240659768830253856242727995687225404094775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219912953481984268195966972505876328169602189265522724338294661368765030893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH3)) = N3.frac (1219912953481984268195966972505876328169602189265522724338294661368765030893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219912953481984268195966972505876328169602189265522724338294661368765030893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219912953481984268195966972505876328169602189265522724338294661368765030893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH3)) = q11EdgeS001G017082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 2 3 q11EdgeS001G017082P06AtanH3 q11EdgeS001G017082P06AtanH2 q11EdgeS001G017082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb8e1fc973b3ee14 : q11EdgeS001G017082P06AtanH1 = N3.frac (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanH1_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 1 5 = q11EdgeS001G017082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH1 = N3.frac (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb8e1fc973b3ee14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH2 = N3.frac (1219912953481984268195966972505876328169602189265522724338294661368765030893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ca3ae5265bb4af9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6262047438850893235225 : Int) * (1219912953481984268195966972505876328169602189265522724338294661368765030893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1527830557194577689098806076966171942458415670593866857399756345395264005339783161206678368161185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH2) = N3.frac (-1527830557194577689098806076966171942458415670593866857399756345395264005339783161206678368161185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1527830557194577689098806076966171942458415670593866857399756345395264005339783161206678368161185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH2)) = N3.frac (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH2)) = q11EdgeS001G017082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 1 4 q11EdgeS001G017082P06AtanH2 q11EdgeS001G017082P06AtanH1 q11EdgeS001G017082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d658ec10bcbc9a88 : q11EdgeS001G017082P06AtanH0 = N3.frac (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanH0_exact : hsum (-q11EdgeS001G017082P06AtanDown ^ 2) 0 6 = q11EdgeS001G017082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge8 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (-6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G017082P06AtanH0 = N3.frac (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d658ec10bcbc9a88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G017082P06AtanH1 = N3.frac (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb8e1fc973b3ee14
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6262047438850893235225 : Int) * (491885174740535651344151208048200366530766328993792923000366855061537492649988183894097563714187871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3080208298692695357941492158964515527042371506268640662553003716993709655354972641267889616530142836616780382788644955975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH1) = N3.frac (-3080208298692695357941492158964515527042371506268640662553003716993709655354972641267889616530142836616780382788644955975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3080208298692695357941492158964515527042371506268640662553003716993709655354972641267889616530142836616780382788644955975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH1)) = N3.frac (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G017082P06AtanDown ^ 2)) * q11EdgeS001G017082P06AtanH1)) = q11EdgeS001G017082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G017082P06AtanDown ^ 2) 0 5 q11EdgeS001G017082P06AtanH1 q11EdgeS001G017082P06AtanH0 q11EdgeS001G017082P06AtanH1_exact hBridge33
theorem q11EdgeS001G017082P06AtanP0_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G017082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G017082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d7e75c9b565f822d : q11EdgeS001G017082P06AtanP1 = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP1_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G017082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP1 = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7e75c9b565f822d
  have hBridge2 : q11EdgeS001G017082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP0 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6262047438850893235225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6262047438850893235225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP0 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 0 q11EdgeS001G017082P06AtanP0 q11EdgeS001G017082P06AtanP1 q11EdgeS001G017082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a95647412950184f : q11EdgeS001G017082P06AtanP2 = N3.frac (39213238126419031452028504504851667180800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP2_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G017082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP2 = N3.frac (39213238126419031452028504504851667180800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a95647412950184f
  have hBridge2 : q11EdgeS001G017082P06AtanP1 = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d7e75c9b565f822d
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6262047438850893235225 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39213238126419031452028504504851667180800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP1 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (39213238126419031452028504504851667180800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39213238126419031452028504504851667180800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39213238126419031452028504504851667180800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP1 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 1 q11EdgeS001G017082P06AtanP1 q11EdgeS001G017082P06AtanP2 q11EdgeS001G017082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70ab0d382cad2c3b : q11EdgeS001G017082P06AtanP3 = N3.frac (245555157378592495071653523753805404626612958366255148811952015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP3_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G017082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP3 = N3.frac (245555157378592495071653523753805404626612958366255148811952015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ab0d382cad2c3b
  have hBridge2 : q11EdgeS001G017082P06AtanP2 = N3.frac (39213238126419031452028504504851667180800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a95647412950184f
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39213238126419031452028504504851667180800625 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (245555157378592495071653523753805404626612958366255148811952015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP2 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (245555157378592495071653523753805404626612958366255148811952015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245555157378592495071653523753805404626612958366255148811952015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (245555157378592495071653523753805404626612958366255148811952015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP2 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 2 q11EdgeS001G017082P06AtanP2 q11EdgeS001G017082P06AtanP3 q11EdgeS001G017082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4c316f20edf86a2 : q11EdgeS001G017082P06AtanP4 = N3.frac (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP4_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G017082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP4 = N3.frac (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4c316f20edf86a2
  have hBridge2 : q11EdgeS001G017082P06AtanP3 = N3.frac (245555157378592495071653523753805404626612958366255148811952015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ab0d382cad2c3b
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245555157378592495071653523753805404626612958366255148811952015625 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP3 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP3 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 3 q11EdgeS001G017082P06AtanP3 q11EdgeS001G017082P06AtanP4 q11EdgeS001G017082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5bb97a14d3cfd6b4 : q11EdgeS001G017082P06AtanP5 = N3.frac (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP5_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G017082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP5 = N3.frac (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bb97a14d3cfd6b4
  have hBridge2 : q11EdgeS001G017082P06AtanP4 = N3.frac (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d4c316f20edf86a2
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1537678044359243152097530173134613411809781889702837603550363937263882884472616000390625 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP4 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP4 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 4 q11EdgeS001G017082P06AtanP4 q11EdgeS001G017082P06AtanP5 q11EdgeS001G017082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7365677bfd5c9c92 : q11EdgeS001G017082P06AtanP6 = N3.frac (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanP6_exact : (q11EdgeS001G017082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G017082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G017082P06AtanP6 = N3.frac (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7365677bfd5c9c92
  have hBridge2 : q11EdgeS001G017082P06AtanP5 = N3.frac (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bb97a14d3cfd6b4
  have hBridge3 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (79133099515 : Int) * (79133099515 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6262047438850893235225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G017082P06AtanDown ^ 2) = (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanDown) := pow_two q11EdgeS001G017082P06AtanDown
  have hBridge10 : (q11EdgeS001G017082P06AtanDown ^ 2) = N3.frac (6262047438850893235225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9629012859457048778110670614625996538294449211156953331073477799658645663448429248518329426960228770009765625 : Int) * (6262047438850893235225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G017082P06AtanP5 * (q11EdgeS001G017082P06AtanDown ^ 2)) = N3.frac (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G017082P06AtanP5 * (q11EdgeS001G017082P06AtanDown ^ 2)) = q11EdgeS001G017082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G017082P06AtanDown ^ 2) 5 q11EdgeS001G017082P06AtanP5 q11EdgeS001G017082P06AtanP6 q11EdgeS001G017082P06AtanP5_exact hBridge19
def q11EdgeS001G017082P06AtanSeries : QI := ⟨((2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Rat) / (9009 * 2 ^ 520)), ((2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082P06AtanShifted : QI := ⟨((2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Rat) / (9009 * 2 ^ 520)), ((2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G017082P06AtanPositive : QI := ⟨((4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G017082P06AtanValue : QI := ⟨((1648111935963 : Rat) / 1099511627776), ((1648111935965 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b36c8bcf4ec3b881 : q11EdgeS001G017082P06AtanSeries.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a52f25589ac79dd1 : q11EdgeS001G017082P06AtanSeries.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanSeries_exact : atser q11EdgeS001G017082P06AtanRatio = q11EdgeS001G017082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G017082P06AtanRatio q11EdgeS001G017082P06AtanDown q11EdgeS001G017082P06AtanUp q11EdgeS001G017082P06AtanH0 q11EdgeS001G017082P06AtanP6 q11EdgeS001G017082P06AtanSeries
    q11EdgeS001G017082P06AtanDown_exact q11EdgeS001G017082P06AtanUp_exact q11EdgeS001G017082P06AtanH0_exact q11EdgeS001G017082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06AtanDown = N3.frac (79133099515) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G017082P06AtanUp = N3.frac (19783274879) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G017082P06AtanH0 = N3.frac (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d658ec10bcbc9a88
  have hBridge7 : q11EdgeS001G017082P06AtanP6 = N3.frac (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7365677bfd5c9c92
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (79133099515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79133099515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G017082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (79133099515 : Int) * (1786418957215534957273610494039122713383443742924383253729093930365675092402315975237076340206605374348464117794325367953593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (141364869116819455077893892308146211981468876062239297137343884842409447427229290484909837747221298748650839320825031644560666770807395 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) = N3.frac (141364869116819455077893892308146211981468876062239297137343884842409447427229290484909837747221298748650839320825031644560666770807395) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (79133099515 : Int) * (60297335315225328276015491874517828633197077970205535115675026630233751398490806030022020577352585560952053462531450677500244140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) = N3.frac (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat)) = N3.frac (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((141364869116819455077893892308146211981468876062239297137343884842409447427229290484909837747221298748650839320825031644560666770807395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) - ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat))) = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((141364869116819455077893892308146211981468876062239297137343884842409447427229290484909837747221298748650839320825031644560666770807395 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4771515035989049797114477306187893225872500803623488815312538918730562557128543374386294631989019908437370944794101610279940991016873779296875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2221695323402957916817540790546150990896696089293138828007666058714442611794107170821293087951198994228377436252291222940687863920273905629494648646813421364135 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) + ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat))) = N3.frac (2221695323402957916817540790546150990896696089293138828007666058714442611794107170821293087951198994228377436252291222940687863920273905629494648646813421364135) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19783274879 : Int) * 1099511627776 - (79133099515 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G017082P06AtanUp - q11EdgeS001G017082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2221695323402957916817540790546150990896696089293138828007666058714442611794107170821293087951198994228377436252291222940687863920273905629494648646813421364135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) + ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P06AtanUp - q11EdgeS001G017082P06AtanDown)) = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G017082P06AtanSeries.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b36c8bcf4ec3b881
  have hBridge52 : q11EdgeS001G017082P06AtanSeries.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a52f25589ac79dd1
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) - ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat))) = q11EdgeS001G017082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanH0) + ((q11EdgeS001G017082P06AtanDown * q11EdgeS001G017082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G017082P06AtanUp - q11EdgeS001G017082P06AtanDown)) = q11EdgeS001G017082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45f91e3dd50b9bac : q11EdgeS001G017082P06AtanShifted.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_992232e3722f8a1a : q11EdgeS001G017082P06AtanShifted.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanShifted_exact : atanS q11EdgeS001G017082P06AtanReduced = q11EdgeS001G017082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G017082P06AtanReduced q11EdgeS001G017082P06AtanRatio q11EdgeS001G017082P06AtanIndex q11EdgeS001G017082P06AtanSeries q11EdgeS001G017082P06AtanShifted
    q11EdgeS001G017082P06AtanIndex_exact q11EdgeS001G017082P06AtanRatio_exact q11EdgeS001G017082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06AtanSeries.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b36c8bcf4ec3b881
  have hBridge5 : q11EdgeS001G017082P06AtanSeries.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a52f25589ac79dd1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G017082P06AtanSeries.lo) = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G017082P06AtanSeries.hi) = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G017082P06AtanShifted.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f91e3dd50b9bac
  have hBridge17 : q11EdgeS001G017082P06AtanShifted.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_992232e3722f8a1a
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G017082P06AtanSeries.lo) = q11EdgeS001G017082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G017082P06AtanSeries.hi) = q11EdgeS001G017082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G017082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17ebc0d68855ed1d : q11EdgeS001G017082P06AtanPositive.lo = N3.frac (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38845b6239d8798d : q11EdgeS001G017082P06AtanPositive.hi = N3.frac (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G017082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G017082P06AtanPositive_exact : atanP q11EdgeS001G017082P06AtanMagnitude = q11EdgeS001G017082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G017082P06AtanMagnitude q11EdgeS001G017082P06AtanReduced q11EdgeS001G017082P06AtanShifted q11EdgeS001G017082P06AtanPositive
    q11EdgeS001G017082P06AtanReduced_exact q11EdgeS001G017082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06AtanMagnitude = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (1 : Int) * 126323733725000000000 < (1755199972526122865289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628876238801122865288 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G017082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G017082P06AtanShifted.lo = N3.frac (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45f91e3dd50b9bac
  have hBridge24 : q11EdgeS001G017082P06AtanShifted.hi = N3.frac (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_992232e3722f8a1a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2221695323431081749507337564558667800339902724541627948674934783812532756843372144816320356422862831910876435420470103763160616185938996442389356809137789559719 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P06AtanShifted.hi) = N3.frac (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2221695323402951303497700909723132190231149712873127768721552236558944588615165810261588907790082094824017499470698128744558379295442057631281099259755315895385 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P06AtanShifted.lo) = N3.frac (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G017082P06AtanPositive.lo = N3.frac (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17ebc0d68855ed1d
  have hBridge46 : q11EdgeS001G017082P06AtanPositive.hi = N3.frac (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38845b6239d8798d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G017082P06AtanShifted.hi) = q11EdgeS001G017082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G017082P06AtanShifted.lo) = q11EdgeS001G017082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G017082P06AtanValue_exact : atanI q11EdgeS001G017082P06AtanArgument = q11EdgeS001G017082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G017082P06AtanArgument q11EdgeS001G017082P06AtanMagnitude q11EdgeS001G017082P06AtanPositive q11EdgeS001G017082P06AtanValue
    q11EdgeS001G017082P06AtanMagnitude_exact q11EdgeS001G017082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06AtanArgument = N3.frac (1755199972526122865289) (126323733725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (126323733725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126323733724999999999 rfl
  have hInt7 : (0 : Int) * 126323733725000000000 ≤ (1755199972526122865289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755199972526122865289 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G017082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G017082P06AtanPositive.lo = N3.frac (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17ebc0d68855ed1d
  have hBridge10 : q11EdgeS001G017082P06AtanPositive.hi = N3.frac (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38845b6239d8798d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1648111935963 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1346314266554886655391625261557578610567210029688833137497693453354692199892448010959269045929398360694645640737911214992650500151349923921236369687098046400112748749737951232 rfl
  have hInt13 : (4420397218808489447420056680613184767189652553564199418645147676289901700333536462340843470001969464019213756902177763832611122462641628923874772339187478807514065397845218057 : Int) * 1099511627776 < ((1648111935963 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1602683332098747555303257336314405465664762789591363931347803740163114737288523295535068980247008694482588172992607652979553326270838226680507300818170791999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G017082P06AtanPositive.lo) = N3.frac (1648111935963) 1099511627776 := root129_rdn_cert (1648111935963 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1648111935965 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1347007739613614692795263939321230896963365906511282391062829747684736590381702958329374126393705884208202767543433255548374382474820307687199628046409131705878453218101428223 rfl
  have hInt17 : (4420397218811172175821645984596475178892231372115817122911632261460749189148013728444038454913015916114320767310252103244640235570686402639489981682535609202888620847539530999 : Int) * 1099511627776 ≤ (1648111935965 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1601989859040019517899618658550753179268606912768914677782667445833070346799268348164963899782701170969031046187085612423829443947367842914544042458859706694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G017082P06AtanPositive.hi) = N3.frac (1648111935965) 1099511627776 := root129_rup_cert (1648111935965 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G017082P06AtanValue.lo = N3.frac (1648111935963) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G017082P06AtanValue.hi = N3.frac (1648111935965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1648111935963 : Int) * 1099511627776 = (1648111935963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G017082P06AtanPositive.lo) = q11EdgeS001G017082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1648111935965 : Int) * 1099511627776 = (1648111935965 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G017082P06AtanPositive.hi) = q11EdgeS001G017082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G017082P06 : EV := ⟨⟨((-850635729429 : Rat) / 1099511627776), ((-425317864713 : Rat) / 549755813888)⟩, ⟨((747836942499 : Rat) / 2199023255552), ((747836942501 : Rat) / 2199023255552)⟩, ⟨((1648111935963 : Rat) / 1099511627776), ((1648111935965 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G017082P06AtU_exact : edge q11EdgeS001G017082P06U q11EdgeS001G017082Y = q11EdgeS001G017082P06 := by
  refine q11Edge082_exact q11EdgeS001G017082P06U q11EdgeS001G017082Y q11EdgeS001G017082P06LogArgument q11EdgeS001G017082P06AtanArgument q11EdgeS001G017082P06LogValue q11EdgeS001G017082P06AtanValue q11EdgeS001G017082P06
    q11EdgeS001G017082P06LogArgument_exact q11EdgeS001G017082P06AtanArgument_exact q11EdgeS001G017082P06LogValue_exact q11EdgeS001G017082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G017082P06U = N3.frac (1755199972526122865289) (1252434383128044805000) := rfl
  have hBridge5 : q11EdgeS001G017082Y = N3.frac (25264746745000000) (250486876625608961) := rfl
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
  have hInt17 : 0 < (1252434383128044805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252434383128044804999 rfl
  have hInt18 : (0 : Int) * 1252434383128044805000 ≤ (1755199972526122865289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1755199972526122865289 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G017082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250486876625608961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250486876625608960 rfl
  have hInt22 : (0 : Int) * 250486876625608961 ≤ (25264746745000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25264746745000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G017082P06LogValue.lo = N3.frac (747836942499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G017082P06LogValue.hi = N3.frac (747836942501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747836942499 : Int) * (2199023255552 : Int) = (747836942499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) = N3.frac (747836942499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (747836942501 : Int) * (2199023255552 : Int) = (747836942501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) = N3.frac (747836942501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G017082P06AtanValue.lo = N3.frac (1648111935963) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G017082P06AtanValue.hi = N3.frac (1648111935965) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747836942499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451186313053 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1451186313053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1755199972526122865289 : Int) * (-1451186313053 : Int) * (2754132334551493948363621007360000 : Int) = (-2547122176800911135607624101317317 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547122176800911135607624101317317) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25264746745000000 : Int) * (1648111935963 : Int) * (4303331772736709294318157824 : Int) = (650611416711200823288046875 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.lo) = N3.frac (650611416711200823288046875) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3884530796264448446211031040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547122176800911135607624101317317 : Int) * 4303331772736709294318157824 + (650611416711200823288046875 : Int) * 2754132334551493948363621007360000) * (3884530796264448446211031040000 : Int) = (-3005262158118113693516606630913 : Int) * 2754132334551493948363621007360000 * 4303331772736709294318157824 := rfl
  have hBridge57 : ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.lo)) = N3.frac (-3005262158118113693516606630913) (3884530796264448446211031040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((747836942501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1451186313051 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1451186313051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1252434383128044805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1755199972526122865289 : Int) * (-1451186313051 : Int) * (2754132334551493948363621007360000 : Int) = (-2547122176797400735662571855586739 : Int) * 1252434383128044805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547122176797400735662571855586739) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250486876625608961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25264746745000000 : Int) * (1648111935965 : Int) * (4303331772736709294318157824 : Int) = (650611416711990346623828125 : Int) * 250486876625608961 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.hi) = N3.frac (650611416711990346623828125) (4303331772736709294318157824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4303331772736709294318157824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2754132334551493948363621007360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547122176797400735662571855586739 : Int) * 4303331772736709294318157824 + (650611416711990346623828125 : Int) * 2754132334551493948363621007360000) * (2754132334551493948363621007360000 : Int) = (-2130730870101726913823321855586739 : Int) * 2754132334551493948363621007360000 * 4303331772736709294318157824 := rfl
  have hBridge77 : ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.hi)) = N3.frac (-2130730870101726913823321855586739) (2754132334551493948363621007360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3884530796264448446211031040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-850635729429 : Int) * 3884530796264448446211031040000 ≤ (-3005262158118113693516606630913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3761412394006325533532605120512 rfl
  have hInt80 : (-3005262158118113693516606630913 : Int) * 1099511627776 < ((-850635729429 : Int)+1) * 3884530796264448446211031040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123118402258122912678425919487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.lo))) = N3.frac (-850635729429) 1099511627776 := root129_rdn_cert (-850635729429 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2754132334551493948363621007360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-850635729426 : Int)-1) * 2754132334551493948363621007360000 < (-2130730870101726913823321855586739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573879932355539518921938133057535 rfl
  have hInt84 : (-2130730870101726913823321855586739 : Int) * 1099511627776 ≤ (-850635729426 : Int) * 2754132334551493948363621007360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1180252402195954429441682874302464 rfl
  have hBridge85 : (rup ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.hi))) = N3.frac (-850635729426) 1099511627776 := root129_rup_cert (-850635729426 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G017082P06.g.lo = N3.frac (-850635729429) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-850635729429 : Int) * 1099511627776 = (-850635729429 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.lo))) = q11EdgeS001G017082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G017082P06.g.hi = N3.frac (-425317864713) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-850635729426 : Int) * 549755813888 = (-425317864713 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G017082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G017082Y * q11EdgeS001G017082P06AtanValue.hi))) = q11EdgeS001G017082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G017082P06.l.lo = N3.frac (747836942499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747836942499 : Int) * 2199023255552 = (747836942499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.lo) = q11EdgeS001G017082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G017082P06.l.hi = N3.frac (747836942501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (747836942501 : Int) * 2199023255552 = (747836942501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G017082P06LogValue.hi) = q11EdgeS001G017082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G017082P06.a.lo = N3.frac (1648111935963) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1648111935963 : Int) * 1099511627776 = (1648111935963 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G017082P06AtanValue.lo = q11EdgeS001G017082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G017082P06.a.hi = N3.frac (1648111935965) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1648111935965 : Int) * 1099511627776 = (1648111935965 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G017082P06AtanValue.hi = q11EdgeS001G017082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G017082P06_exact : edge (q11EdgeS001G017082X - pinnedEdge 6) q11EdgeS001G017082Y = q11EdgeS001G017082P06 := by
  rw [q11EdgeS001G017082P06U_exact]
  exact q11EdgeS001G017082P06AtU_exact

end Li2Lean.P0.Q11Data
end
