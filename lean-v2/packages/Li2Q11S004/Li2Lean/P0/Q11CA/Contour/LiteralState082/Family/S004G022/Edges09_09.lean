/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082F00U : Rat := ((14816717964440210383269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082F00LogArgument : Rat := ((240877176368138425738938519870169839875126361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082F00AtanArgument : Rat := ((4938905988146736794423 : Rat) / 1539915045650000000000)
theorem q11EdgeS004G022082F00U_exact : q11EdgeS004G022082X + frequencyEdge 0 = q11EdgeS004G022082F00U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 2 + (1 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (14816717964440210383269 : Int) * 5813945009834792405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G022082X + frequencyEdge 0) = N3.frac (14816717964440210383269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082F00U = N3.frac (14816717964440210383269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14816717964440210383269 : Int) * 5813945009834792405000 = (14816717964440210383269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X + frequencyEdge 0) = q11EdgeS004G022082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082F00LogArgument_exact : q11EdgeS004G022082F00U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082F00LogArgument := by
  have hBridge1 : q11EdgeS004G022082F00U = N3.frac (14816717964440210383269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14816717964440210383269 : Int) * (14816717964440210383269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (219535131237765251483636019870169839875126361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082F00U * q11EdgeS004G022082F00U) = N3.frac (219535131237765251483636019870169839875126361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00U ^ 2) = (q11EdgeS004G022082F00U * q11EdgeS004G022082F00U) := pow_two q11EdgeS004G022082F00U
  have hBridge8 : (q11EdgeS004G022082F00U ^ 2) = N3.frac (219535131237765251483636019870169839875126361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((219535131237765251483636019870169839875126361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082F00U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082F00LogArgument = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 = (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082F00U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082F00AtanArgument_exact : q11EdgeS004G022082F00U / q11EdgeS004G022082Y = q11EdgeS004G022082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G022082F00U = N3.frac (14816717964440210383269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14816717964440210383269 : Int) * 1162789001966958481 * (1539915045650000000000 : Int) = (4938905988146736794423 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082F00U / q11EdgeS004G022082Y) = N3.frac (4938905988146736794423) (1539915045650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082F00AtanArgument = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hInt10 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4938905988146736794423 : Int) * 1539915045650000000000 = (4938905988146736794423 : Int) * 1539915045650000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082F00U / q11EdgeS004G022082Y) = q11EdgeS004G022082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082F00LogK : Int := 3
def q11EdgeS004G022082F00LogDown : Rat := ((61213000643 : Rat) / 68719476736)
def q11EdgeS004G022082F00LogUp : Rat := ((979408010289 : Rat) / 1099511627776)
def q11EdgeS004G022082F00LogY : Rat := ((-7506476093 : Rat) / 129932477379)
theorem q11EdgeS004G022082F00LogK_exact : logRed q11EdgeS004G022082F00LogArgument = q11EdgeS004G022082F00LogK := by
  have hBridge1 : q11EdgeS004G022082F00LogArgument = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11258843112737372894158264999190393329827241 : Int) * 240877176368138425738938519870169839875126361 + (-80231992842173433596947506464730809294723087 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082F00LogArgument.num = (240877176368138425738938519870169839875126361 : Int) ∧ q11EdgeS004G022082F00LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (11258843112737372894158264999190393329827241) (-80231992842173433596947506464730809294723087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 240877176368138425738938519870169839875126361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (240877176368138425738938519870169839875126361 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 240877176368138425738938519870169839875126361 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270415652619063074839188733195565472200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240877176368138425738938519870169839875126361 : Int) * 1 * (270415652619063074839188733195565472200000000 : Int) = (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082F00LogArgument / pow2z (3 : Int)) = N3.frac (240877176368138425738938519870169839875126361) (270415652619063074839188733195565472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (270415652619063074839188733195565472200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270415652619063074839188733195565472199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (240877176368138425738938519870169839875126361 : Int) * 3 ≤ (4 : Int) * 270415652619063074839188733195565472200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359031081371837022139939373171752369174620917 rfl
  have hBridge42 : (q11EdgeS004G022082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (270415652619063074839188733195565472200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270415652619063074839188733195565472199999999 rfl
  have hInt45 : (2 : Int) * 270415652619063074839188733195565472200000000 ≤ (240877176368138425738938519870169839875126361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181800223866289127538438093219378575225379083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G022082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 240877176368138425738938519870169839875126361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G022082F00LogDown_exact : rdn (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK) = q11EdgeS004G022082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogArgument = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270415652619063074839188733195565472200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240877176368138425738938519870169839875126361 : Int) * 1 * (270415652619063074839188733195565472200000000 : Int) = (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK) = N3.frac (240877176368138425738938519870169839875126361) (270415652619063074839188733195565472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (270415652619063074839188733195565472200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (979408010288 : Int) * 270415652619063074839188733195565472200000000 ≤ (240877176368138425738938519870169839875126361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250958160093314861662485714246279763197403136 rfl
  have hInt18 : (240877176368138425738938519870169839875126361 : Int) * 1099511627776 < ((979408010288 : Int)+1) * 270415652619063074839188733195565472200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19457492525748213176703018949285709002596863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK)) = N3.frac (979408010288) 1099511627776 := root129_rdn_cert (979408010288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F00LogDown = N3.frac (61213000643) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979408010288 : Int) * 68719476736 = (61213000643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK)) = q11EdgeS004G022082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F00LogUp_exact : rup (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK) = q11EdgeS004G022082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G022082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogArgument = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270415652619063074839188733195565472200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240877176368138425738938519870169839875126361 : Int) * 1 * (270415652619063074839188733195565472200000000 : Int) = (240877176368138425738938519870169839875126361 : Int) * 33801956577382884354898591649445684025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK) = N3.frac (240877176368138425738938519870169839875126361) (270415652619063074839188733195565472200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (270415652619063074839188733195565472200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((979408010289 : Int)-1) * 270415652619063074839188733195565472200000000 < (240877176368138425738938519870169839875126361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250958160093314861662485714246279763197403135 rfl
  have hInt18 : (240877176368138425738938519870169839875126361 : Int) * 1099511627776 ≤ (979408010289 : Int) * 270415652619063074839188733195565472200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19457492525748213176703018949285709002596864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK)) = N3.frac (979408010289) 1099511627776 := root129_rup_cert (979408010289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F00LogUp = N3.frac (979408010289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (979408010289 : Int) * 1099511627776 = (979408010289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082F00LogArgument / pow2z q11EdgeS004G022082F00LogK)) = q11EdgeS004G022082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F00LogY_exact : logCoordinate q11EdgeS004G022082F00LogDown = q11EdgeS004G022082F00LogY := by
  have hBridge1 : q11EdgeS004G022082F00LogDown = N3.frac (61213000643) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((61213000643 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-7506476093 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082F00LogDown - (1 : Rat)) = N3.frac (-7506476093) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((61213000643 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (129932477379 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082F00LogDown + (1 : Rat)) = N3.frac (129932477379) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-7506476093 : Int) * 68719476736 * (129932477379 : Int) = (-7506476093 : Int) * 68719476736 * (129932477379 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082F00LogDown - (1 : Rat)) / (q11EdgeS004G022082F00LogDown + (1 : Rat))) = N3.frac (-7506476093) (129932477379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082F00LogDown = ((q11EdgeS004G022082F00LogDown - (1 : Rat)) / (q11EdgeS004G022082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082F00LogDown = N3.frac (-7506476093) (129932477379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt23 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-7506476093 : Int) * 129932477379 = (-7506476093 : Int) * 129932477379 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082F00LogDown = q11EdgeS004G022082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082F00LogH0 : Rat := ((528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932 : Rat) / 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385)
def q11EdgeS004G022082F00LogH1 : Rat := ((10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403 : Rat) / 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985)
def q11EdgeS004G022082F00LogH2 : Rat := ((371393124965693061316204055891451587128078679208579871963880698455392 : Rat) / 1852537653624509046123292926493396182939428044652021398032860580762585)
def q11EdgeS004G022082F00LogH3 : Rat := ((3143348747459449971312097396539569981032803175 : Rat) / 21946314648723721434018527498811659903500863837)
def q11EdgeS004G022082F00LogH4 : Rat := ((20690451122922315411988 : Rat) / 185706935456287813806051)
def q11EdgeS004G022082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F00LogP1 : Rat := ((56347183334780544649 : Rat) / 16882448677844346709641)
def q11EdgeS004G022082F00LogP2 : Rat := ((3175005069763370340431760609481082533201 : Rat) / 285017073360048330311928928555995583162348881)
def q11EdgeS004G022082F00LogP3 : Rat := ((178902592754814321787798078194259455196441326510151405391449 : Rat) / 4811786113310413106813747861021808267375137778316938696189248261721)
def q11EdgeS004G022082F00LogP4 : Rat := ((10080657193023104162372925444044835091743851209512893172939693362569091267306401 : Rat) / 81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161)
def q11EdgeS004G022082F00LogP5 : Rat := ((568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249 : Rat) / 1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201)
def q11EdgeS004G022082F00LogP6 : Rat := ((32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601 : Rat) / 23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841)
theorem q11EdgeS004G022082F00LogH6_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 6 0 = q11EdgeS004G022082F00LogH6 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082F00LogH5_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 5 1 = q11EdgeS004G022082F00LogH5 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 16882448677844346709641 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH6)) = q11EdgeS004G022082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 5 0 q11EdgeS004G022082F00LogH6 q11EdgeS004G022082F00LogH5 q11EdgeS004G022082F00LogH6_exact hBridge32
theorem q11EdgeS004G022082F00LogH4_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 4 2 = q11EdgeS004G022082F00LogH4 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH4 = N3.frac (20690451122922315411988) (185706935456287813806051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (1 : Int) * (185706935456287813806051 : Int) = (56347183334780544649 : Int) * 16882448677844346709641 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH5) = N3.frac (56347183334780544649) (185706935456287813806051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185706935456287813806051 + (56347183334780544649 : Int) * 9) * (185706935456287813806051 : Int) = (20690451122922315411988 : Int) * 9 * 185706935456287813806051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH5)) = N3.frac (20690451122922315411988) (185706935456287813806051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20690451122922315411988 : Int) * 185706935456287813806051 = (20690451122922315411988 : Int) * 185706935456287813806051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH5)) = q11EdgeS004G022082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 4 1 q11EdgeS004G022082F00LogH5 q11EdgeS004G022082F00LogH4 q11EdgeS004G022082F00LogH5_exact hBridge32
theorem q11EdgeS004G022082F00LogH3_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 3 3 = q11EdgeS004G022082F00LogH3 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH3 = N3.frac (3143348747459449971312097396539569981032803175) (21946314648723721434018527498811659903500863837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH4 = N3.frac (20690451122922315411988) (185706935456287813806051) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (185706935456287813806051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3135187806960531633431218214115951414785837691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (20690451122922315411988 : Int) * (3135187806960531633431218214115951414785837691 : Int) = (1165848642702619697268454631945509463852212 : Int) * 16882448677844346709641 * 185706935456287813806051 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH4) = N3.frac (1165848642702619697268454631945509463852212) (3135187806960531633431218214115951414785837691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3135187806960531633431218214115951414785837691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21946314648723721434018527498811659903500863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3135187806960531633431218214115951414785837691 + (1165848642702619697268454631945509463852212 : Int) * 7) * (21946314648723721434018527498811659903500863837 : Int) = (3143348747459449971312097396539569981032803175 : Int) * 7 * 3135187806960531633431218214115951414785837691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH4)) = N3.frac (3143348747459449971312097396539569981032803175) (21946314648723721434018527498811659903500863837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21946314648723721434018527498811659903500863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21946314648723721434018527498811659903500863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3143348747459449971312097396539569981032803175 : Int) * 21946314648723721434018527498811659903500863837 = (3143348747459449971312097396539569981032803175 : Int) * 21946314648723721434018527498811659903500863837 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH4)) = q11EdgeS004G022082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 3 2 q11EdgeS004G022082F00LogH4 q11EdgeS004G022082F00LogH3 q11EdgeS004G022082F00LogH4_exact hBridge32
theorem q11EdgeS004G022082F00LogH2_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 2 4 = q11EdgeS004G022082F00LogH2 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH2 = N3.frac (371393124965693061316204055891451587128078679208579871963880698455392) (1852537653624509046123292926493396182939428044652021398032860580762585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH3 = N3.frac (3143348747459449971312097396539569981032803175) (21946314648723721434018527498811659903500863837) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21946314648723721434018527498811659903500863837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (370507530724901809224658585298679236587885608930404279606572116152517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (3143348747459449971312097396539569981032803175 : Int) * (370507530724901809224658585298679236587885608930404279606572116152517 : Int) = (177118848158250418309094118554470108038614055635118471461716460575 : Int) * 16882448677844346709641 * 21946314648723721434018527498811659903500863837 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH3) = N3.frac (177118848158250418309094118554470108038614055635118471461716460575) (370507530724901809224658585298679236587885608930404279606572116152517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370507530724901809224658585298679236587885608930404279606572116152517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1852537653624509046123292926493396182939428044652021398032860580762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 370507530724901809224658585298679236587885608930404279606572116152517 + (177118848158250418309094118554470108038614055635118471461716460575 : Int) * 5) * (1852537653624509046123292926493396182939428044652021398032860580762585 : Int) = (371393124965693061316204055891451587128078679208579871963880698455392 : Int) * 5 * 370507530724901809224658585298679236587885608930404279606572116152517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH3)) = N3.frac (371393124965693061316204055891451587128078679208579871963880698455392) (1852537653624509046123292926493396182939428044652021398032860580762585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1852537653624509046123292926493396182939428044652021398032860580762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1852537653624509046123292926493396182939428044652021398032860580762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (371393124965693061316204055891451587128078679208579871963880698455392 : Int) * 1852537653624509046123292926493396182939428044652021398032860580762585 = (371393124965693061316204055891451587128078679208579871963880698455392 : Int) * 1852537653624509046123292926493396182939428044652021398032860580762585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH3)) = q11EdgeS004G022082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 2 3 q11EdgeS004G022082F00LogH3 q11EdgeS004G022082F00LogH2 q11EdgeS004G022082F00LogH3_exact hBridge32
theorem q11EdgeS004G022082F00LogH1_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 1 5 = q11EdgeS004G022082F00LogH1 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH1 = N3.frac (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403) (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH2 = N3.frac (371393124965693061316204055891451587128078679208579871963880698455392) (1852537653624509046123292926493396182939428044652021398032860580762585) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1852537653624509046123292926493396182939428044652021398032860580762585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (371393124965693061316204055891451587128078679208579871963880698455392 : Int) * (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) = (20926956501718968302723213309856797356109293337717803162038276915920455845290666790797408 : Int) * 16882448677844346709641 * 1852537653624509046123292926493396182939428044652021398032860580762585 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH2) = N3.frac (20926956501718968302723213309856797356109293337717803162038276915920455845290666790797408) (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 + (20926956501718968302723213309856797356109293337717803162038276915920455845290666790797408 : Int) * 3) * (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) = (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403 : Int) * 3 * 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH2)) = N3.frac (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403) (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403 : Int) * 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 = (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403 : Int) * 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH2)) = q11EdgeS004G022082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 1 4 q11EdgeS004G022082F00LogH2 q11EdgeS004G022082F00LogH1 q11EdgeS004G022082F00LogH2_exact hBridge32
theorem q11EdgeS004G022082F00LogH0_exact : hsum (q11EdgeS004G022082F00LogY ^ 2) 0 6 = q11EdgeS004G022082F00LogH0 := by
  have hBridge1 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt2 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge6 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge8 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F00LogH0 = N3.frac (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932) (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F00LogH1 = N3.frac (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403) (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985) := rfl
  have hInt19 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56347183334780544649 : Int) * (10446050910198372659243600352166568973087877862255234651730028346405695591082565995907991403 : Int) * (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) = (588605545761398883679989178117437118674716896966128873694370429987585841630930125779324274385832216187949652547 : Int) * 16882448677844346709641 * 31275371861089961072822631416570136527195305706752550545703970208469325405711825987351581985 := rfl
  have hBridge23 : ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH1) = N3.frac (588605545761398883679989178117437118674716896966128873694370429987585841630930125779324274385832216187949652547) (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 + (588605545761398883679989178117437118674716896966128873694370429987585841630930125779324274385832216187949652547 : Int) * 1) * (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) = (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932 : Int) * 1 * 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH1)) = N3.frac (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932) (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932 : Int) * 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 = (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932 : Int) * 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F00LogY ^ 2) * q11EdgeS004G022082F00LogH1)) = q11EdgeS004G022082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 0 5 q11EdgeS004G022082F00LogH1 q11EdgeS004G022082F00LogH0 q11EdgeS004G022082F00LogH1_exact hBridge32
theorem q11EdgeS004G022082F00LogP0_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F00LogP0 := by
  have hBridge1 : q11EdgeS004G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082F00LogP1_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F00LogP1 := by
  have hBridge1 : q11EdgeS004G022082F00LogP1 = N3.frac (56347183334780544649) (16882448677844346709641) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56347183334780544649 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 1 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP0 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56347183334780544649 : Int) * 16882448677844346709641 = (56347183334780544649 : Int) * 16882448677844346709641 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP0 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 0 q11EdgeS004G022082F00LogP0 q11EdgeS004G022082F00LogP1 q11EdgeS004G022082F00LogP0_exact hBridge19
theorem q11EdgeS004G022082F00LogP2_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F00LogP2 := by
  have hBridge1 : q11EdgeS004G022082F00LogP2 = N3.frac (3175005069763370340431760609481082533201) (285017073360048330311928928555995583162348881) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP1 = N3.frac (56347183334780544649) (16882448677844346709641) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (285017073360048330311928928555995583162348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56347183334780544649 : Int) * (56347183334780544649 : Int) * (285017073360048330311928928555995583162348881 : Int) = (3175005069763370340431760609481082533201 : Int) * 16882448677844346709641 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP1 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (3175005069763370340431760609481082533201) (285017073360048330311928928555995583162348881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (285017073360048330311928928555995583162348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (285017073360048330311928928555995583162348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3175005069763370340431760609481082533201 : Int) * 285017073360048330311928928555995583162348881 = (3175005069763370340431760609481082533201 : Int) * 285017073360048330311928928555995583162348881 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP1 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 1 q11EdgeS004G022082F00LogP1 q11EdgeS004G022082F00LogP2 q11EdgeS004G022082F00LogP1_exact hBridge19
theorem q11EdgeS004G022082F00LogP3_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F00LogP3 := by
  have hBridge1 : q11EdgeS004G022082F00LogP3 = N3.frac (178902592754814321787798078194259455196441326510151405391449) (4811786113310413106813747861021808267375137778316938696189248261721) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP2 = N3.frac (3175005069763370340431760609481082533201) (285017073360048330311928928555995583162348881) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (285017073360048330311928928555995583162348881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4811786113310413106813747861021808267375137778316938696189248261721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3175005069763370340431760609481082533201 : Int) * (56347183334780544649 : Int) * (4811786113310413106813747861021808267375137778316938696189248261721 : Int) = (178902592754814321787798078194259455196441326510151405391449 : Int) * 285017073360048330311928928555995583162348881 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP2 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (178902592754814321787798078194259455196441326510151405391449) (4811786113310413106813747861021808267375137778316938696189248261721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4811786113310413106813747861021808267375137778316938696189248261721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4811786113310413106813747861021808267375137778316938696189248261721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178902592754814321787798078194259455196441326510151405391449 : Int) * 4811786113310413106813747861021808267375137778316938696189248261721 = (178902592754814321787798078194259455196441326510151405391449 : Int) * 4811786113310413106813747861021808267375137778316938696189248261721 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP2 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 2 q11EdgeS004G022082F00LogP2 q11EdgeS004G022082F00LogP3 q11EdgeS004G022082F00LogP2_exact hBridge19
theorem q11EdgeS004G022082F00LogP4_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F00LogP4 := by
  have hBridge1 : q11EdgeS004G022082F00LogP4 = N3.frac (10080657193023104162372925444044835091743851209512893172939693362569091267306401) (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP3 = N3.frac (178902592754814321787798078194259455196441326510151405391449) (4811786113310413106813747861021808267375137778316938696189248261721) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (4811786113310413106813747861021808267375137778316938696189248261721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178902592754814321787798078194259455196441326510151405391449 : Int) * (56347183334780544649 : Int) * (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 : Int) = (10080657193023104162372925444044835091743851209512893172939693362569091267306401 : Int) * 4811786113310413106813747861021808267375137778316938696189248261721 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP3 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (10080657193023104162372925444044835091743851209512893172939693362569091267306401) (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10080657193023104162372925444044835091743851209512893172939693362569091267306401 : Int) * 81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 = (10080657193023104162372925444044835091743851209512893172939693362569091267306401 : Int) * 81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP3 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 3 q11EdgeS004G022082F00LogP3 q11EdgeS004G022082F00LogP4 q11EdgeS004G022082F00LogP3_exact hBridge19
theorem q11EdgeS004G022082F00LogP5_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F00LogP5 := by
  have hBridge1 : q11EdgeS004G022082F00LogP5 = N3.frac (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249) (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP4 = N3.frac (10080657193023104162372925444044835091743851209512893172939693362569091267306401) (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10080657193023104162372925444044835091743851209512893172939693362569091267306401 : Int) * (56347183334780544649 : Int) * (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 : Int) = (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249 : Int) * 81234732106727171617721120562519835135572222614941689729101221320699546508342405161952161 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP4 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249) (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249 : Int) * 1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 = (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249 : Int) * 1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP4 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 4 q11EdgeS004G022082F00LogP4 q11EdgeS004G022082F00LogP5 q11EdgeS004G022082F00LogP4_exact hBridge19
theorem q11EdgeS004G022082F00LogP6_exact : (q11EdgeS004G022082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F00LogP6 := by
  have hBridge1 : q11EdgeS004G022082F00LogP6 = N3.frac (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601) (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841) := rfl
  have hBridge2 : q11EdgeS004G022082F00LogP5 = N3.frac (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249) (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201) := rfl
  have hBridge3 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hInt4 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge8 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge10 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge9.trans hBridge8
  have hInt11 : (1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568016638990347078965423278560817495528112638816588723592627336289070228134546298580209573943998249 : Int) * (56347183334780544649 : Int) * (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 : Int) = (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601 : Int) * 1371441195650255840040431068992383637704514475148089999517852586930571592530632386028076991367227397864599484201 * 16882448677844346709641 := rfl
  have hBridge15 : (q11EdgeS004G022082F00LogP5 * (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601) (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601 : Int) * 23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 = (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601 : Int) * 23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 := rfl
  have hBridge19 : (q11EdgeS004G022082F00LogP5 * (q11EdgeS004G022082F00LogY ^ 2)) = q11EdgeS004G022082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00LogY ^ 2) 5 q11EdgeS004G022082F00LogP5 q11EdgeS004G022082F00LogP6 q11EdgeS004G022082F00LogP5_exact hBridge19
def q11EdgeS004G022082F00LogPositive : QI := ⟨((33737285495 : Rat) / 17179869184), ((1079593135841 : Rat) / 549755813888)⟩
theorem q11EdgeS004G022082F00LogPositive_exact : logPos q11EdgeS004G022082F00LogArgument q11EdgeS004G022082F00LogK = q11EdgeS004G022082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082F00LogArgument q11EdgeS004G022082F00LogK q11EdgeS004G022082F00LogDown q11EdgeS004G022082F00LogUp q11EdgeS004G022082F00LogY q11EdgeS004G022082F00LogH0 q11EdgeS004G022082F00LogP6 q11EdgeS004G022082F00LogPositive
    q11EdgeS004G022082F00LogDown_exact q11EdgeS004G022082F00LogUp_exact q11EdgeS004G022082F00LogY_exact q11EdgeS004G022082F00LogH0_exact q11EdgeS004G022082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00LogDown = N3.frac (61213000643) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G022082F00LogUp = N3.frac (979408010289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F00LogY = N3.frac (-7506476093) (129932477379) := rfl
  have hBridge7 : q11EdgeS004G022082F00LogH0 = N3.frac (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932) (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385) := rfl
  have hBridge8 : q11EdgeS004G022082F00LogP6 = N3.frac (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601) (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (61213000643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61213000642 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (129932477379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129932477378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-7506476093 : Int) * 1 < (0 : Int) * 129932477379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7506476092 rfl
  have hBridge16 : q11EdgeS004G022082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082F00LogY) = N3.frac (7506476093) (129932477379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-7506476093) (129932477379))
  have hInt18 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-7506476093 : Int) * (528593465871109897299245950740185137634912789828980778688067616398257648965924398746588965950768380394058751069932 : Int) * (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) = (-3967874214477497863452474996158255390050387418991177773778503466861015808817097670836669238207033862408331934143882729135676 : Int) * 129932477379 * 528004860325348498415565961562067700516238072932014649814373245968270063124293468620809641676382548177870801417385 := rfl
  have hBridge22 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0) = N3.frac (-3967874214477497863452474996158255390050387418991177773778503466861015808817097670836669238207033862408331934143882729135676) (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3967874214477497863452474996158255390050387418991177773778503466861015808817097670836669238207033862408331934143882729135676 : Int) * (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) = (-7935748428954995726904949992316510780100774837982355547557006933722031617634195341673338476414067724816663868287765458271352 : Int) * 1 * 68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) = N3.frac (-7935748428954995726904949992316510780100774837982355547557006933722031617634195341673338476414067724816663868287765458271352) (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3008363757503610892836910963941087197981823754462925443524942901686818316673208730808310930053124746379583859873258900565146738267732909611374739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7506476093 : Int) * (32006137694394941862862960699116976685537970527600899358048381669254276688290042388765802132564037665618539824922319601 : Int) * (3008363757503610892836910963941087197981823754462925443524942901686818316673208730808310930053124746379583859873258900565146738267732909611374739 : Int) = (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 129932477379 * 23153285600246931722415511567178145260952015103676594414739846901405691981385465851337686515405548352940897402492055816196420113881841 := rfl
  have hBridge32 : ((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) = N3.frac (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893) (3008363757503610892836910963941087197981823754462925443524942901686818316673208730808310930053124746379583859873258900565146738267732909611374739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (129932477379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-7506476093 : Int) * (-7506476093 : Int) * (16882448677844346709641 : Int) = (56347183334780544649 : Int) * 129932477379 * 129932477379 := rfl
  have hBridge37 : (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) = N3.frac (56347183334780544649) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082F00LogY ^ 2) = (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogY) := pow_two q11EdgeS004G022082F00LogY
  have hBridge39 : (q11EdgeS004G022082F00LogY ^ 2) = N3.frac (56347183334780544649) (16882448677844346709641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 16882448677844346709641 - (56347183334780544649 : Int) * 1) * (16882448677844346709641 : Int) = (16826101494509566164992 : Int) * 1 * 16882448677844346709641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2)) = N3.frac (16826101494509566164992) (16882448677844346709641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3008363757503610892836910963941087197981823754462925443524942901686818316673208730808310930053124746379583859873258900565146738267732909611374739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16882448677844346709641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2998322985136020336218036163573183528681885646555845060610488162194033764010159857016679831715982881229665761651999378108900523141499218525421568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16826101494509566164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 16882448677844346709641 * (2998322985136020336218036163573183528681885646555845060610488162194033764010159857016679831715982881229665761651999378108900523141499218525421568 : Int) = (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 3008363757503610892836910963941087197981823754462925443524942901686818316673208730808310930053124746379583859873258900565146738267732909611374739 * (16826101494509566164992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))) = N3.frac (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893) (2998322985136020336218036163573183528681885646555845060610488162194033764010159857016679831715982881229665761651999378108900523141499218525421568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2998322985136020336218036163573183528681885646555845060610488162194033764010159857016679831715982881229665761651999378108900523141499218525421568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * (1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 : Int) = (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 1 * 2998322985136020336218036163573183528681885646555845060610488162194033764010159857016679831715982881229665761651999378108900523141499218525421568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2)))) = N3.frac (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893) (1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G022082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G022082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((979408010289 : Int) * 68719476736 - (61213000643 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (979408010288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (61213000643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (979408010288 : Int) = (1 : Int) * 1099511627776 * (61213000643 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) / q11EdgeS004G022082F00LogDown) = N3.frac (1) (979408010288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7935748428954995726904949992316510780100774837982355547557006933722031617634195341673338476414067724816663868287765458271352 : Int) * 1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 - (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915) * (577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840 : Int) = (-66763854250245890173784802015297326216297632519453954008157775268777793188303622852691737001787604329732972125773918375582502036224294921712028397 : Int) * 68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 * 1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) = N3.frac (-66763854250245890173784802015297326216297632519453954008157775268777793188303622852691737001787604329732972125773918375582502036224294921712028397) (577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-66763854250245890173784802015297326216297632519453954008157775268777793188303622852691737001787604329732972125773918375582502036224294921712028397 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840) * (55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000 : Int) = (108093484840663040919624745830322185064784224873986485312029511000190963144289476096968482623140582294276841335346540890911572698474698487702739646234144292932259 : Int) * 577177174638683914721971961487837829271262986962000174167518971222351499571955772475710867605326704636710659118009880285963350704738599566143651840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogK : Rat) * L2.lo)) = N3.frac (108093484840663040919624745830322185064784224873986485312029511000190963144289476096968482623140582294276841335346540890911572698474698487702739646234144292932259) (55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7935748428954995726904949992316510780100774837982355547557006933722031617634195341673338476414067724816663868287765458271352 : Int) * 1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 + (240253307432241771193705699023120151700429154609174747676489224137596661098656416241227105484060365528517097253347797667011798893 : Int) * 68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915) * (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) = (-22254618083415235059579359729711169020969794905645714892569575401407360763867012301087563678782366194953916466430820472472538986140030440875626929 : Int) * 68604979570225398350672141642145745001792650033417545691902658330835052928660163176930795095781671079671575573548977649833915 * 1499161492568010168109018081786591764340942823277922530305244081097016882005079928508339915857991440614832880825999689054450261570749609262710784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) = N3.frac (-22254618083415235059579359729711169020969794905645714892569575401407360763867012301087563678782366194953916466430820472472538986140030440875626929) (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (979408010288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-22254618083415235059579359729711169020969794905645714892569575401407360763867012301087563678782366194953916466430820472472538986140030440875626929 : Int) * 979408010288 + (1 : Int) * 192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280) * (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) = (-22254618083218797630514782248868029562322264432280211630391774290834489024169413300621547397487072043892810156535208187466415451699849371037864369 : Int) * 192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 * 979408010288 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) / q11EdgeS004G022082F00LogDown)) = N3.frac (-22254618083218797630514782248868029562322264432280211630391774290834489024169413300621547397487072043892810156535208187466415451699849371037864369) (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22254618083218797630514782248868029562322264432280211630391774290834489024169413300621547397487072043892810156535208187466415451699849371037864369 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280) * (18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000 : Int) = (36031161613573086587185426128081272269516264245406130499212354234775629690111883695699131827623521414232826425536715778966850287031708744807885634581577194841887 : Int) * 192392391546227971573990653829279276423754328987333391389172990407450499857318590825236955868442234878903553039336626761987783568246199855381217280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) / q11EdgeS004G022082F00LogDown)) + ((q11EdgeS004G022082F00LogK : Rat) * L2.hi)) = N3.frac (36031161613573086587185426128081272269516264245406130499212354234775629690111883695699131827623521414232826425536715778966850287031708744807885634581577194841887) (18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2159186271680 : Int) * 55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000 ≤ (108093484840663040919624745830322185064784224873986485312029511000190963144289476096968482623140582294276841335346540890911572698474698487702739646234144292932259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4788019250243153676231047142718382970065583490428226730728172707160161933919817255369262720919419178991795281302102768266612283402414760514379952408665190825984 rfl
  have hInt115 : (108093484840663040919624745830322185064784224873986485312029511000190963144289476096968482623140582294276841335346540890911572698474698487702739646234144292932259 : Int) * 1099511627776 < ((2159186271680 : Int)+1) * 55043904746883765670964428089889319350363062568855302254440209505305433232493951079913222084553404296561304008294094112964949675058231312384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50255885496640611994733380947170936380297479078427075523712036798145271298574133824543959363633985117569508726991991344698337391655816551869620047591334809174015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogK : Rat) * L2.lo))) = N3.frac (2159186271680) 1099511627776 := root129_rdn_cert (2159186271680 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2159186271682 : Int)-1) * 18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000 < (36031161613573086587185426128081272269516264245406130499212354234775629690111883695699131827623521414232826425536715778966850287031708744807885634581577194841887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3852461635726796769991476659147470645174067820751760736287543236614929278869192219475884192179073887099964336865204797668604011618587880468658162003086317453311 rfl
  have hInt119 : (36031161613573086587185426128081272269516264245406130499212354234775629690111883695699131827623521414232826425536715778966850287031708744807885634581577194841887 : Int) * 1099511627776 ≤ (2159186271682 : Int) * 18347968248961255223654809363296439783454354189618434084813403168435144410831317026637740694851134765520434669431364704321649891686077104128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14495506613234458453663332704148969138280286368866673348525859931820215131962124807161856502672060878420470332566159906653045880067489223659341837996913682546688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) / q11EdgeS004G022082F00LogDown)) + ((q11EdgeS004G022082F00LogK : Rat) * L2.hi))) = N3.frac (2159186271682) 1099511627776 := root129_rup_cert (2159186271682 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082F00LogPositive.lo = N3.frac (33737285495) (17179869184) := rfl
  have hBridge122 : q11EdgeS004G022082F00LogPositive.hi = N3.frac (1079593135841) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2159186271680 : Int) * 17179869184 = (33737285495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogK : Rat) * L2.lo))) = q11EdgeS004G022082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2159186271682 : Int) * 549755813888 = (1079593135841 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082F00LogY * q11EdgeS004G022082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F00LogY) * q11EdgeS004G022082F00LogP6) / ((1 : Rat) - (q11EdgeS004G022082F00LogY ^ 2))))) + ((q11EdgeS004G022082F00LogUp - q11EdgeS004G022082F00LogDown) / q11EdgeS004G022082F00LogDown)) + ((q11EdgeS004G022082F00LogK : Rat) * L2.hi))) = q11EdgeS004G022082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082F00LogValue : QI := ⟨((33737285495 : Rat) / 17179869184), ((1079593135841 : Rat) / 549755813888)⟩
theorem q11EdgeS004G022082F00LogValue_exact : logI q11EdgeS004G022082F00LogArgument = q11EdgeS004G022082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082F00LogArgument q11EdgeS004G022082F00LogK q11EdgeS004G022082F00LogPositive q11EdgeS004G022082F00LogValue q11EdgeS004G022082F00LogK_exact q11EdgeS004G022082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00LogArgument = N3.frac (240877176368138425738938519870169839875126361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (240877176368138425738938519870169839875126361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240877176368138425738938519870169839875126360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F00LogPositive.lo = N3.frac (33737285495) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G022082F00LogPositive.hi = N3.frac (1079593135841) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G022082F00LogValue.lo = N3.frac (33737285495) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G022082F00LogValue.hi = N3.frac (1079593135841) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33737285495 : Int) * 17179869184 = (33737285495 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G022082F00LogPositive.lo = q11EdgeS004G022082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1079593135841 : Int) * 549755813888 = (1079593135841 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G022082F00LogPositive.hi = q11EdgeS004G022082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082F00AtanMagnitude : Rat := ((4938905988146736794423 : Rat) / 1539915045650000000000)
def q11EdgeS004G022082F00AtanReduced : Rat := ((1539915045650000000000 : Rat) / 4938905988146736794423)
def q11EdgeS004G022082F00AtanRatio : Rat := ((1220754194453263205577 : Rat) / 21295538998236947177692)
def q11EdgeS004G022082F00AtanDown : Rat := ((31514427307 : Rat) / 549755813888)
def q11EdgeS004G022082F00AtanUp : Rat := ((63028854615 : Rat) / 1099511627776)
def q11EdgeS004G022082F00AtanIndex : Nat := 1
theorem q11EdgeS004G022082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082F00AtanArgument = q11EdgeS004G022082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082F00AtanArgument = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (0 : Int) * 1539915045650000000000 ≤ (4938905988146736794423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938905988146736794423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082F00AtanMagnitude = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4938905988146736794423 : Int) * 1539915045650000000000 = (4938905988146736794423 : Int) * 1539915045650000000000 := rfl
  have hBridge11 : q11EdgeS004G022082F00AtanArgument = q11EdgeS004G022082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082F00AtanMagnitude = q11EdgeS004G022082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G022082F00AtanMagnitude = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt5 : (1 : Int) * 1539915045650000000000 < (4938905988146736794423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3398990942496736794422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1539915045650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1539915045650000000000 * (4938905988146736794423 : Int) = (1539915045650000000000 : Int) * 1 * (4938905988146736794423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082F00AtanMagnitude) = N3.frac (1539915045650000000000) (4938905988146736794423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082F00AtanReduced = N3.frac (1539915045650000000000) (4938905988146736794423) := rfl
  have hInt14 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1539915045650000000000 : Int) * 4938905988146736794423 = (1539915045650000000000 : Int) * 4938905988146736794423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082F00AtanMagnitude) = q11EdgeS004G022082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082F00AtanIndex_exact : atIdx q11EdgeS004G022082F00AtanReduced = q11EdgeS004G022082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G022082F00AtanReduced = N3.frac (1539915045650000000000) (4938905988146736794423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4938905988146736794423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938905988146736794422 rfl
  have hInt12 : (1 : Int) * 4938905988146736794423 ≤ (1539915045650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7380414377053263205577 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (4938905988146736794423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4938905988146736794422 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1539915045650000000000 : Int) * 8 < (3 : Int) * 4938905988146736794423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2497397599240210383268 rfl
  have hBridge25 : q11EdgeS004G022082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G022082F00AtanIndex]
theorem q11EdgeS004G022082F00AtanRatio_exact : (q11EdgeS004G022082F00AtanReduced - (q11EdgeS004G022082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082F00AtanReduced * ((q11EdgeS004G022082F00AtanIndex : Rat) / 4)) = q11EdgeS004G022082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G022082F00AtanReduced = N3.frac (1539915045650000000000) (4938905988146736794423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G022082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G022082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19755623952586947177692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1539915045650000000000 : Int) * 4 - (1 : Int) * 4938905988146736794423) * (19755623952586947177692 : Int) = (1220754194453263205577 : Int) * 4938905988146736794423 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082F00AtanReduced - ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1220754194453263205577) (19755623952586947177692) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1539915045650000000000 : Int) * (1 : Int) * (4938905988146736794423 : Int) = (384978761412500000000 : Int) * 4938905988146736794423 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082F00AtanReduced * ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (384978761412500000000) (4938905988146736794423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4938905988146736794423 + (384978761412500000000 : Int) * 1) * (4938905988146736794423 : Int) = (5323884749559236794423 : Int) * 1 * 4938905988146736794423 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082F00AtanReduced * ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5323884749559236794423) (4938905988146736794423) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19755623952586947177692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4938905988146736794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21295538998236947177692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5323884749559236794423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1220754194453263205577 : Int) * 4938905988146736794423 * (21295538998236947177692 : Int) = (1220754194453263205577 : Int) * 19755623952586947177692 * (5323884749559236794423 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F00AtanReduced - ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F00AtanReduced * ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1220754194453263205577) (21295538998236947177692) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082F00AtanRatio = N3.frac (1220754194453263205577) (21295538998236947177692) := rfl
  have hInt35 : (21295538998236947177692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21295538998236947177692 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1220754194453263205577 : Int) * 21295538998236947177692 = (1220754194453263205577 : Int) * 21295538998236947177692 := rfl
  have hBridge38 : ((q11EdgeS004G022082F00AtanReduced - ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F00AtanReduced * ((q11EdgeS004G022082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082F00AtanDown_exact : rdn q11EdgeS004G022082F00AtanRatio = q11EdgeS004G022082F00AtanDown := by
  have hBridge1 : q11EdgeS004G022082F00AtanRatio = N3.frac (1220754194453263205577) (21295538998236947177692) := rfl
  have hInt2 : 0 < (21295538998236947177692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63028854614 : Int) * 21295538998236947177692 ≤ (1220754194453263205577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11043311532988299235864 rfl
  have hInt4 : (1220754194453263205577 : Int) * 1099511627776 < ((63028854614 : Int)+1) * 21295538998236947177692 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10252227465248647941827 rfl
  have hBridge5 : (rdn q11EdgeS004G022082F00AtanRatio) = N3.frac (63028854614) 1099511627776 := root129_rdn_cert (63028854614 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63028854614 : Int) * 549755813888 = (31514427307 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082F00AtanRatio) = q11EdgeS004G022082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082F00AtanUp_exact : rup q11EdgeS004G022082F00AtanRatio = q11EdgeS004G022082F00AtanUp := by
  have hBridge1 : q11EdgeS004G022082F00AtanRatio = N3.frac (1220754194453263205577) (21295538998236947177692) := rfl
  have hInt2 : 0 < (21295538998236947177692 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63028854615 : Int)-1) * 21295538998236947177692 < (1220754194453263205577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11043311532988299235863 rfl
  have hInt4 : (1220754194453263205577 : Int) * 1099511627776 ≤ (63028854615 : Int) * 21295538998236947177692 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10252227465248647941828 rfl
  have hBridge5 : (rup q11EdgeS004G022082F00AtanRatio) = N3.frac (63028854615) 1099511627776 := root129_rup_cert (63028854615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F00AtanUp = N3.frac (63028854615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63028854615 : Int) * 1099511627776 = (63028854615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082F00AtanRatio) = q11EdgeS004G022082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082F00AtanH0 : Rat := ((793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807 : Rat) / (315 * 2 ^ 390))
def q11EdgeS004G022082F00AtanH1 : Rat := ((874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497 : Rat) / (315 * 2 ^ 312))
def q11EdgeS004G022082F00AtanH2 : Rat := ((1735168131072713461034046837637876452344074639997136058705471966012716167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS004G022082F00AtanH3 : Rat := ((819999172681831828810768109578424296279936029965 : Rat) / (63 * 2 ^ 156))
def q11EdgeS004G022082F00AtanH4 : Rat := ((301418870162166958635613 : Rat) / (9 * 2 ^ 78))
def q11EdgeS004G022082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F00AtanP1 : Rat := ((993159128488187272249 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G022082F00AtanP2 : Rat := ((986365054499415675453357690529919245518001 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G022082F00AtanP3 : Rat := ((979617457897843014140593691362755013156983357254809027217254249 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G022082F00AtanP4 : Rat := ((972916020737635255623411282690251669712419279628456418481331980325747422926815036001 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G022082F00AtanP5 : Rat := ((966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G022082F00AtanP6 : Rat := ((959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G022082F00AtanH6_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 6 0 = q11EdgeS004G022082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082F00AtanH5_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 5 1 = q11EdgeS004G022082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-993159128488187272249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH6)) = q11EdgeS004G022082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 5 0 q11EdgeS004G022082F00AtanH6 q11EdgeS004G022082F00AtanH5 q11EdgeS004G022082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5243830d48a040cb : q11EdgeS004G022082F00AtanH4 = N3.frac (301418870162166958635613) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanH4_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 4 2 = q11EdgeS004G022082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH4 = N3.frac (301418870162166958635613) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5243830d48a040cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-993159128488187272249 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-90287193498926115659 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH5) = N3.frac (-90287193498926115659) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-90287193498926115659 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301418870162166958635613 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH5)) = N3.frac (301418870162166958635613) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301418870162166958635613 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301418870162166958635613 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH5)) = q11EdgeS004G022082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 4 1 q11EdgeS004G022082F00AtanH5 q11EdgeS004G022082F00AtanH4 q11EdgeS004G022082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a187aacb69e07616 : q11EdgeS004G022082F00AtanH3 = N3.frac (819999172681831828810768109578424296279936029965) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanH3_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 3 3 = q11EdgeS004G022082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH3 = N3.frac (819999172681831828810768109578424296279936029965) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a187aacb69e07616
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH4 = N3.frac (301418870162166958635613) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5243830d48a040cb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-993159128488187272249 : Int) * (301418870162166958635613 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-299356902400151811257801260640700325218003637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH4) = N3.frac (-299356902400151811257801260640700325218003637) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-299356902400151811257801260640700325218003637 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (819999172681831828810768109578424296279936029965 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH4)) = N3.frac (819999172681831828810768109578424296279936029965) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (819999172681831828810768109578424296279936029965 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (819999172681831828810768109578424296279936029965 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH4)) = q11EdgeS004G022082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 3 2 q11EdgeS004G022082F00AtanH4 q11EdgeS004G022082F00AtanH3 q11EdgeS004G022082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c7982de5ac9e036 : q11EdgeS004G022082F00AtanH2 = N3.frac (1735168131072713461034046837637876452344074639997136058705471966012716167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanH2_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 2 4 = q11EdgeS004G022082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH2 = N3.frac (1735168131072713461034046837637876452344074639997136058705471966012716167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c7982de5ac9e036
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH3 = N3.frac (819999172681831828810768109578424296279936029965) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a187aacb69e07616
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-993159128488187272249 : Int) * (819999172681831828810768109578424296279936029965 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-814389663701722679902327931186792334720964197960270639096827676941285 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH3) = N3.frac (-814389663701722679902327931186792334720964197960270639096827676941285) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-814389663701722679902327931186792334720964197960270639096827676941285 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1735168131072713461034046837637876452344074639997136058705471966012716167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH3)) = N3.frac (1735168131072713461034046837637876452344074639997136058705471966012716167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1735168131072713461034046837637876452344074639997136058705471966012716167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1735168131072713461034046837637876452344074639997136058705471966012716167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH3)) = q11EdgeS004G022082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 2 3 q11EdgeS004G022082F00AtanH3 q11EdgeS004G022082F00AtanH2 q11EdgeS004G022082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cf24526e7ca7d134 : q11EdgeS004G022082F00AtanH1 = N3.frac (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanH1_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 1 5 = q11EdgeS004G022082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH1 = N3.frac (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf24526e7ca7d134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH2 = N3.frac (1735168131072713461034046837637876452344074639997136058705471966012716167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6c7982de5ac9e036
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-993159128488187272249 : Int) * (1735168131072713461034046837637876452344074639997136058705471966012716167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1723298068836652802356219218396586233765914217141192611059541872265177914507109518415192749583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH2) = N3.frac (-1723298068836652802356219218396586233765914217141192611059541872265177914507109518415192749583) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1723298068836652802356219218396586233765914217141192611059541872265177914507109518415192749583 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH2)) = N3.frac (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH2)) = q11EdgeS004G022082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 1 4 q11EdgeS004G022082F00AtanH2 q11EdgeS004G022082F00AtanH1 q11EdgeS004G022082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c810540b860ea112 : q11EdgeS004G022082F00AtanH0 = N3.frac (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanH0_exact : hsum (-q11EdgeS004G022082F00AtanDown ^ 2) 0 6 = q11EdgeS004G022082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge8 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (-993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F00AtanH0 = N3.frac (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c810540b860ea112
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F00AtanH1 = N3.frac (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf24526e7ca7d134
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-993159128488187272249 : Int) * (874365134633099123179976902452708773271249612530704670062531742586067131487708741076940350720497 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-868383715092665255141152747874539877203236226395814872261794613574731800929862898039732407206928300699736812243587753 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH1) = N3.frac (-868383715092665255141152747874539877203236226395814872261794613574731800929862898039732407206928300699736812243587753) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-868383715092665255141152747874539877203236226395814872261794613574731800929862898039732407206928300699736812243587753 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH1)) = N3.frac (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F00AtanDown ^ 2)) * q11EdgeS004G022082F00AtanH1)) = q11EdgeS004G022082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F00AtanDown ^ 2) 0 5 q11EdgeS004G022082F00AtanH1 q11EdgeS004G022082F00AtanH0 q11EdgeS004G022082F00AtanH1_exact hBridge33
theorem q11EdgeS004G022082F00AtanP0_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78857538f151da4e : q11EdgeS004G022082F00AtanP1 = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP1_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP1 = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78857538f151da4e
  have hBridge2 : q11EdgeS004G022082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP0 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (993159128488187272249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (993159128488187272249 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP0 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 0 q11EdgeS004G022082F00AtanP0 q11EdgeS004G022082F00AtanP1 q11EdgeS004G022082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8dcc98baa1201a90 : q11EdgeS004G022082F00AtanP2 = N3.frac (986365054499415675453357690529919245518001) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP2_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP2 = N3.frac (986365054499415675453357690529919245518001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8dcc98baa1201a90
  have hBridge2 : q11EdgeS004G022082F00AtanP1 = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_78857538f151da4e
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (993159128488187272249 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (986365054499415675453357690529919245518001 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP1 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (986365054499415675453357690529919245518001) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986365054499415675453357690529919245518001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (986365054499415675453357690529919245518001 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP1 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 1 q11EdgeS004G022082F00AtanP1 q11EdgeS004G022082F00AtanP2 q11EdgeS004G022082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b6f97ecd29f3c32e : q11EdgeS004G022082F00AtanP3 = N3.frac (979617457897843014140593691362755013156983357254809027217254249) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP3_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP3 = N3.frac (979617457897843014140593691362755013156983357254809027217254249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b6f97ecd29f3c32e
  have hBridge2 : q11EdgeS004G022082F00AtanP2 = N3.frac (986365054499415675453357690529919245518001) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8dcc98baa1201a90
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (986365054499415675453357690529919245518001 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (979617457897843014140593691362755013156983357254809027217254249 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP2 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (979617457897843014140593691362755013156983357254809027217254249) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979617457897843014140593691362755013156983357254809027217254249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (979617457897843014140593691362755013156983357254809027217254249 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP2 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 2 q11EdgeS004G022082F00AtanP2 q11EdgeS004G022082F00AtanP3 q11EdgeS004G022082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_258fc84f95900638 : q11EdgeS004G022082F00AtanP4 = N3.frac (972916020737635255623411282690251669712419279628456418481331980325747422926815036001) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP4_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP4 = N3.frac (972916020737635255623411282690251669712419279628456418481331980325747422926815036001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_258fc84f95900638
  have hBridge2 : q11EdgeS004G022082F00AtanP3 = N3.frac (979617457897843014140593691362755013156983357254809027217254249) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b6f97ecd29f3c32e
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979617457897843014140593691362755013156983357254809027217254249 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (972916020737635255623411282690251669712419279628456418481331980325747422926815036001 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP3 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (972916020737635255623411282690251669712419279628456418481331980325747422926815036001) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (972916020737635255623411282690251669712419279628456418481331980325747422926815036001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (972916020737635255623411282690251669712419279628456418481331980325747422926815036001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP3 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 3 q11EdgeS004G022082F00AtanP3 q11EdgeS004G022082F00AtanP4 q11EdgeS004G022082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_14fd233d1b1bdf82 : q11EdgeS004G022082F00AtanP5 = N3.frac (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP5_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP5 = N3.frac (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14fd233d1b1bdf82
  have hBridge2 : q11EdgeS004G022082F00AtanP4 = N3.frac (972916020737635255623411282690251669712419279628456418481331980325747422926815036001) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_258fc84f95900638
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (972916020737635255623411282690251669712419279628456418481331980325747422926815036001 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP4 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP4 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 4 q11EdgeS004G022082F00AtanP4 q11EdgeS004G022082F00AtanP5 q11EdgeS004G022082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41b028e963b62855 : q11EdgeS004G022082F00AtanP6 = N3.frac (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanP6_exact : (q11EdgeS004G022082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G022082F00AtanP6 = N3.frac (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_41b028e963b62855
  have hBridge2 : q11EdgeS004G022082F00AtanP5 = N3.frac (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_14fd233d1b1bdf82
  have hBridge3 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31514427307 : Int) * (31514427307 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (993159128488187272249 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F00AtanDown ^ 2) = (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanDown) := pow_two q11EdgeS004G022082F00AtanDown
  have hBridge10 : (q11EdgeS004G022082F00AtanDown ^ 2) = N3.frac (993159128488187272249) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (966260427247984965548261918239498834472934535546409598965336466995609957105678797832824963510686923236249 : Int) * (993159128488187272249 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F00AtanP5 * (q11EdgeS004G022082F00AtanDown ^ 2)) = N3.frac (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F00AtanP5 * (q11EdgeS004G022082F00AtanDown ^ 2)) = q11EdgeS004G022082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F00AtanDown ^ 2) 5 q11EdgeS004G022082F00AtanP5 q11EdgeS004G022082F00AtanP6 q11EdgeS004G022082F00AtanP5_exact hBridge19
def q11EdgeS004G022082F00AtanSeries : QI := ⟨((98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223 : Rat) / (4095 * 2 ^ 507)), ((98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS004G022082F00AtanShifted : QI := ⟨((49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527 : Rat) / (390529632568359375 * 2 ^ 507)), ((49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G022082F00AtanPositive : QI := ⟨((207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Rat) / (390529632568359375 * 2 ^ 507)), ((207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS004G022082F00AtanValue : QI := ⟨((1394791986547 : Rat) / 1099511627776), ((1394791986549 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8a22e9a6da2285fb : q11EdgeS004G022082F00AtanSeries.lo = N3.frac (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d00806611cb4716b : q11EdgeS004G022082F00AtanSeries.hi = N3.frac (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanSeries_exact : atser q11EdgeS004G022082F00AtanRatio = q11EdgeS004G022082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082F00AtanRatio q11EdgeS004G022082F00AtanDown q11EdgeS004G022082F00AtanUp q11EdgeS004G022082F00AtanH0 q11EdgeS004G022082F00AtanP6 q11EdgeS004G022082F00AtanSeries
    q11EdgeS004G022082F00AtanDown_exact q11EdgeS004G022082F00AtanUp_exact q11EdgeS004G022082F00AtanH0_exact q11EdgeS004G022082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00AtanDown = N3.frac (31514427307) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082F00AtanUp = N3.frac (63028854615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F00AtanH0 = N3.frac (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c810540b860ea112
  have hBridge7 : q11EdgeS004G022082F00AtanP6 = N3.frac (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_41b028e963b62855
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (31514427307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31514427307 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (31514427307 : Int) * (793476061204220035664404295671020714433204307466187589953575800416019019112453903028071875291272971017961883472341822807 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (25005943650665075195578816623382917091496422854722446164017488066924971736148872185366598294237991496639477567985921119907076190749 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) = N3.frac (25005943650665075195578816623382917091496422854722446164017488066924971736148872185366598294237991496639477567985921119907076190749) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31514427307 : Int) * (959650363818232230401368942847116184230501199214513839365992698652518387354266999921101957878465995012471202645810854708554001 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) = N3.frac (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat)) = N3.frac (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((25005943650665075195578816623382917091496422854722446164017488066924971736148872185366598294237991496639477567985921119907076190749 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) - ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat))) = N3.frac (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((25005943650665075195578816623382917091496422854722446164017488066924971736148872185366598294237991496639477567985921119907076190749 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (30242831630685782586228416982642880602515349774822121890045051869577547570756915425282542386896292540491948274212272248784263735598505307 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98248575500131911937866613568877348474083413004803953248780902087210439636100166049706389729749644003458012331411700542345333633179740117545353892593360633 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) + ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat))) = N3.frac (98248575500131911937866613568877348474083413004803953248780902087210439636100166049706389729749644003458012331411700542345333633179740117545353892593360633) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63028854615 : Int) * 549755813888 - (31514427307 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G022082F00AtanUp - q11EdgeS004G022082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((98248575500131911937866613568877348474083413004803953248780902087210439636100166049706389729749644003458012331411700542345333633179740117545353892593360633 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) + ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F00AtanUp - q11EdgeS004G022082F00AtanDown)) = N3.frac (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082F00AtanSeries.lo = N3.frac (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a22e9a6da2285fb
  have hBridge52 : q11EdgeS004G022082F00AtanSeries.hi = N3.frac (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d00806611cb4716b
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) - ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat))) = q11EdgeS004G022082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanH0) + ((q11EdgeS004G022082F00AtanDown * q11EdgeS004G022082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F00AtanUp - q11EdgeS004G022082F00AtanDown)) = q11EdgeS004G022082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35cebd986caa2a97 : q11EdgeS004G022082F00AtanShifted.lo = N3.frac (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3caff0233641341c : q11EdgeS004G022082F00AtanShifted.hi = N3.frac (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanShifted_exact : atanS q11EdgeS004G022082F00AtanReduced = q11EdgeS004G022082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082F00AtanReduced q11EdgeS004G022082F00AtanRatio q11EdgeS004G022082F00AtanIndex q11EdgeS004G022082F00AtanSeries q11EdgeS004G022082F00AtanShifted
    q11EdgeS004G022082F00AtanIndex_exact q11EdgeS004G022082F00AtanRatio_exact q11EdgeS004G022082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082F00AtanSeries.lo = N3.frac (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a22e9a6da2285fb
  have hBridge9 : q11EdgeS004G022082F00AtanSeries.hi = N3.frac (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d00806611cb4716b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98248575500131892884882686236834319150180713939789173664110543949273648907717488215851420152892926075456308586747400032417920879448223383459200465535017223 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G022082F00AtanSeries.lo) = N3.frac (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (98248575501692405140203526189422714765099406171556945118191675630028829253979303900105186142639372212936161699319353286845109038545567688395779372125740793 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G022082F00AtanSeries.hi) = N3.frac (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082F00AtanShifted.lo = N3.frac (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35cebd986caa2a97
  have hBridge21 : q11EdgeS004G022082F00AtanShifted.hi = N3.frac (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3caff0233641341c
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G022082F00AtanSeries.lo) = q11EdgeS004G022082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G022082F00AtanSeries.hi) = q11EdgeS004G022082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5ec06f2a1fd07327 : q11EdgeS004G022082F00AtanPositive.lo = N3.frac (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd94bdfb207f1eda : q11EdgeS004G022082F00AtanPositive.hi = N3.frac (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F00AtanPositive_exact : atanP q11EdgeS004G022082F00AtanMagnitude = q11EdgeS004G022082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082F00AtanMagnitude q11EdgeS004G022082F00AtanReduced q11EdgeS004G022082F00AtanShifted q11EdgeS004G022082F00AtanPositive
    q11EdgeS004G022082F00AtanReduced_exact q11EdgeS004G022082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00AtanMagnitude = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (1 : Int) * 1539915045650000000000 < (4938905988146736794423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3398990942496736794422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082F00AtanShifted.lo = N3.frac (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35cebd986caa2a97
  have hBridge24 : q11EdgeS004G022082F00AtanShifted.hi = N3.frac (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3caff0233641341c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (49455468107801059591184740974438031600917436947317381062318068579904713500262098331939442703057557834860204413184959188222633471448505088948490102167855078289955366327209 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F00AtanShifted.hi) = N3.frac (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) - (49455468107652237545023814079805875318483839453693067689006750957675800572026763965021231245691244418679109021362235313133788629701035370151096156381101791427995397565527 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F00AtanShifted.lo) = N3.frac (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082F00AtanPositive.lo = N3.frac (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ec06f2a1fd07327
  have hBridge46 : q11EdgeS004G022082F00AtanPositive.hi = N3.frac (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd94bdfb207f1eda
  have hInt47 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F00AtanShifted.hi) = q11EdgeS004G022082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F00AtanShifted.lo) = q11EdgeS004G022082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082F00AtanValue_exact : atanI q11EdgeS004G022082F00AtanArgument = q11EdgeS004G022082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082F00AtanArgument q11EdgeS004G022082F00AtanMagnitude q11EdgeS004G022082F00AtanPositive q11EdgeS004G022082F00AtanValue
    q11EdgeS004G022082F00AtanMagnitude_exact q11EdgeS004G022082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00AtanArgument = N3.frac (4938905988146736794423) (1539915045650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1539915045650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539915045649999999999 rfl
  have hInt7 : (0 : Int) * 1539915045650000000000 ≤ (4938905988146736794423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4938905988146736794423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F00AtanPositive.lo = N3.frac (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5ec06f2a1fd07327
  have hBridge10 : q11EdgeS004G022082F00AtanPositive.hi = N3.frac (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd94bdfb207f1eda
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1394791986547 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 155455212519331797232137156039470640010114294092512366389074787536635109978949002146119267734848547845412765629169239104714015706475335808204211945559613814730082532458496 rfl
  have hInt13 : (207573262565810633967641704203400640905845622511266676087537470379086510245573102891078645317404615366119430108275590953936337758351433824926507367410169426143249087376471 : Int) * 1099511627776 < ((1394791986547 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8174359494031251567960644357367965072004226153414761454358783659088375083027832598106696963327447314900722792490410440973785386730238954410293919656386185269917467541503 rfl
  have hBridge14 : (rdn q11EdgeS004G022082F00AtanPositive.lo) = N3.frac (1394791986547) 1099511627776 := root129_rdn_cert (1394791986547 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1394791986549 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155457211628887575381493443545249890486084119937424434296685852202965277578522870301730642240276299859111929616848786773027417094645828831793178501255194748904886457335807 rfl
  have hInt17 : (207573262565959456014620778958099612432279709006875182486259380602545058813025605113975474200080812956021655323589194804826750042207201791452340318662950586818281585464233 : Int) * 1099511627776 ≤ (1394791986549 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8172360384475473418604356851588714596034400308502693546747718992758207483453964442495322457899695301201558804810862772660383998559745930821327363960805251095113542664192 rfl
  have hBridge18 : (rup q11EdgeS004G022082F00AtanPositive.hi) = N3.frac (1394791986549) 1099511627776 := root129_rup_cert (1394791986549 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082F00AtanValue.lo = N3.frac (1394791986547) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082F00AtanValue.hi = N3.frac (1394791986549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1394791986547 : Int) * 1099511627776 = (1394791986547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082F00AtanPositive.lo) = q11EdgeS004G022082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1394791986549 : Int) * 1099511627776 = (1394791986549 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082F00AtanPositive.hi) = q11EdgeS004G022082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082F00 : EV := ⟨⟨((1057536115187 : Rat) / 1099511627776), ((132192014399 : Rat) / 137438953472)⟩, ⟨((33737285495 : Rat) / 34359738368), ((1079593135841 : Rat) / 1099511627776)⟩, ⟨((1394791986547 : Rat) / 1099511627776), ((1394791986549 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082F00AtU_exact : edge q11EdgeS004G022082F00U q11EdgeS004G022082Y = q11EdgeS004G022082F00 := by
  refine q11Edge082_exact q11EdgeS004G022082F00U q11EdgeS004G022082Y q11EdgeS004G022082F00LogArgument q11EdgeS004G022082F00AtanArgument q11EdgeS004G022082F00LogValue q11EdgeS004G022082F00AtanValue q11EdgeS004G022082F00
    q11EdgeS004G022082F00LogArgument_exact q11EdgeS004G022082F00AtanArgument_exact q11EdgeS004G022082F00LogValue_exact q11EdgeS004G022082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F00U = N3.frac (14816717964440210383269) (5813945009834792405000) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (5813945009834792405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5813945009834792404999 rfl
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (14816717964440210383269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14816717964440210383269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082F00LogValue.lo = N3.frac (33737285495) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G022082F00LogValue.hi = N3.frac (1079593135841) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (33737285495 : Int) * (34359738368 : Int) = (33737285495 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) = N3.frac (33737285495) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1079593135841 : Int) * (1099511627776 : Int) = (1079593135841 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) = N3.frac (1079593135841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082F00AtanValue.lo = N3.frac (1394791986547) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082F00AtanValue.hi = N3.frac (1394791986549) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((33737285495 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-622452873 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) - (1 : Rat)) = N3.frac (-622452873) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (199765629423862653939393495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14816717964440210383269 : Int) * (-622452873 : Int) * (199765629423862653939393495040000 : Int) = (-9222708665396520789790220181837 : Int) * 5813945009834792405000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) - (1 : Rat))) = N3.frac (-9222708665396520789790220181837) (199765629423862653939393495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1394791986547 : Int) * (9988281471193132696969674752 : Int) = (10068099213917707925955703125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.lo) = N3.frac (10068099213917707925955703125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (199765629423862653939393495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (199765629423862653939393495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9222708665396520789790220181837 : Int) * 9988281471193132696969674752 + (10068099213917707925955703125 : Int) * 199765629423862653939393495040000) * (199765629423862653939393495040000 : Int) = (192139275612957637729323842318163 : Int) * 199765629423862653939393495040000 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.lo)) = N3.frac (192139275612957637729323842318163) (199765629423862653939393495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1079593135841 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-19918491935 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) - (1 : Rat)) = N3.frac (-19918491935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14816717964440210383269 : Int) * (-19918491935 : Int) * (1278500028312720985212118368256000 : Int) = (-59025335455574389461769367087103 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) - (1 : Rat))) = N3.frac (-59025335455574389461769367087103) (1278500028312720985212118368256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1394791986549 : Int) * (9988281471193132696969674752 : Int) = (10068099213932144629508671875 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.hi) = N3.frac (10068099213932144629508671875) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1278500028312720985212118368256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-59025335455574389461769367087103 : Int) * 9988281471193132696969674752 + (10068099213932144629508671875 : Int) * 1278500028312720985212118368256000) * (1278500028312720985212118368256000 : Int) = (1229691363927740123115340632912897 : Int) * 1278500028312720985212118368256000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.hi)) = N3.frac (1229691363927740123115340632912897) (1278500028312720985212118368256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (199765629423862653939393495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1057536115187 : Int) * 199765629423862653939393495040000 ≤ (192139275612957637729323842318163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106980374582611867550200247615488 rfl
  have hInt80 : (192139275612957637729323842318163 : Int) * 1099511627776 < ((1057536115187 : Int)+1) * 199765629423862653939393495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92785254841250786389193247424511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.lo))) = N3.frac (1057536115187) 1099511627776 := root129_rdn_cert (1057536115187 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1278500028312720985212118368256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1057536115192 : Int)-1) * 1278500028312720985212118368256000 < (1229691363927740123115340632912897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860690419729005229669287116931071 rfl
  have hInt84 : (1229691363927740123115340632912897 : Int) * 1099511627776 ≤ (1057536115192 : Int) * 1278500028312720985212118368256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417809608583715755542831251324928 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.hi))) = N3.frac (1057536115192) 1099511627776 := root129_rup_cert (1057536115192 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082F00.g.lo = N3.frac (1057536115187) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1057536115187 : Int) * 1099511627776 = (1057536115187 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.lo))) = q11EdgeS004G022082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082F00.g.hi = N3.frac (132192014399) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1057536115192 : Int) * 137438953472 = (132192014399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F00AtanValue.hi))) = q11EdgeS004G022082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082F00.l.lo = N3.frac (33737285495) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (33737285495 : Int) * 34359738368 = (33737285495 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.lo) = q11EdgeS004G022082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082F00.l.hi = N3.frac (1079593135841) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1079593135841 : Int) * 1099511627776 = (1079593135841 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F00LogValue.hi) = q11EdgeS004G022082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082F00.a.lo = N3.frac (1394791986547) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1394791986547 : Int) * 1099511627776 = (1394791986547 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082F00AtanValue.lo = q11EdgeS004G022082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082F00.a.hi = N3.frac (1394791986549) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1394791986549 : Int) * 1099511627776 = (1394791986549 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082F00AtanValue.hi = q11EdgeS004G022082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082F00_exact : edge (q11EdgeS004G022082X + frequencyEdge 0) q11EdgeS004G022082Y = q11EdgeS004G022082F00 := by
  rw [q11EdgeS004G022082F00U_exact]
  exact q11EdgeS004G022082F00AtU_exact

end Li2Lean.P0.Q11Data
end
