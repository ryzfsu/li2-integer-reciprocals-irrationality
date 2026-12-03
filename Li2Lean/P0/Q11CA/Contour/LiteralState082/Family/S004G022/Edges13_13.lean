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
def q11EdgeS004G022082F04U : Rat := ((38072498003779380003269 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082F04LogArgument : Rat := ((1470857149378158049500984205133109586450686361 : Rat) / 33801956577382884354898591649445684025000000)
def q11EdgeS004G022082F04AtanArgument : Rat := ((38072498003779380003269 : Rat) / 4619745136950000000000)
theorem q11EdgeS004G022082F04U_exact : q11EdgeS004G022082X + frequencyEdge 4 = q11EdgeS004G022082F04U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 2 + (9 : Int) * 5813945009834792405000) * (5813945009834792405000 : Int) = (38072498003779380003269 : Int) * 5813945009834792405000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G022082X + frequencyEdge 4) = N3.frac (38072498003779380003269) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082F04U = N3.frac (38072498003779380003269) (5813945009834792405000) := rfl
  have hInt9 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38072498003779380003269 : Int) * 5813945009834792405000 = (38072498003779380003269 : Int) * 5813945009834792405000 := rfl
  have hBridge12 : (q11EdgeS004G022082X + frequencyEdge 4) = q11EdgeS004G022082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082F04LogArgument_exact : q11EdgeS004G022082F04U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082F04LogArgument := by
  have hBridge1 : q11EdgeS004G022082F04U = N3.frac (38072498003779380003269) (5813945009834792405000) := rfl
  have hInt2 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38072498003779380003269 : Int) * (38072498003779380003269 : Int) * (33801956577382884354898591649445684025000000 : Int) = (1449515104247784875245681705133109586450686361 : Int) * 5813945009834792405000 * 5813945009834792405000 := rfl
  have hBridge6 : (q11EdgeS004G022082F04U * q11EdgeS004G022082F04U) = N3.frac (1449515104247784875245681705133109586450686361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04U ^ 2) = (q11EdgeS004G022082F04U * q11EdgeS004G022082F04U) := pow_two q11EdgeS004G022082F04U
  have hBridge8 : (q11EdgeS004G022082F04U ^ 2) = N3.frac (1449515104247784875245681705133109586450686361) (33801956577382884354898591649445684025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1449515104247784875245681705133109586450686361 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 33801956577382884354898591649445684025000000) * (33801956577382884354898591649445684025000000 : Int) = (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082F04U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082F04LogArgument = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := rfl
  have hInt23 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 = (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 := rfl
  have hBridge26 : ((q11EdgeS004G022082F04U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082F04AtanArgument_exact : q11EdgeS004G022082F04U / q11EdgeS004G022082Y = q11EdgeS004G022082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G022082F04U = N3.frac (38072498003779380003269) (5813945009834792405000) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38072498003779380003269 : Int) * 1162789001966958481 * (4619745136950000000000 : Int) = (38072498003779380003269 : Int) * 5813945009834792405000 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082F04U / q11EdgeS004G022082Y) = N3.frac (38072498003779380003269) (4619745136950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082F04AtanArgument = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hInt10 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (38072498003779380003269 : Int) * 4619745136950000000000 = (38072498003779380003269 : Int) * 4619745136950000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082F04U / q11EdgeS004G022082Y) = q11EdgeS004G022082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082F04LogK : Int := 6
def q11EdgeS004G022082F04LogDown : Rat := ((11680690989 : Rat) / 17179869184)
def q11EdgeS004G022082F04LogUp : Rat := ((747564223297 : Rat) / 1099511627776)
def q11EdgeS004G022082F04LogY : Rat := ((-5499178195 : Rat) / 28860560173)
theorem q11EdgeS004G022082F04LogK_exact : logRed q11EdgeS004G022082F04LogArgument = q11EdgeS004G022082F04LogK := by
  have hBridge1 : q11EdgeS004G022082F04LogArgument = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := rfl
  have hInt2 : (33801956577382884354898591649445684025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-16302776658606236411300315609058139285532759 : Int) * 1470857149378158049500984205133109586450686361 + (709398450001882086505079329362956231031192684 : Int) * 33801956577382884354898591649445684025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082F04LogArgument.num = (1470857149378158049500984205133109586450686361 : Int) ∧ q11EdgeS004G022082F04LogArgument.den = (33801956577382884354898591649445684025000000 : Nat) := N3.canonical hInt2 (-16302776658606236411300315609058139285532759) (709398450001882086505079329362956231031192684) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1470857149378158049500984205133109586450686361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1470857149378158049500984205133109586450686361 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1470857149378158049500984205133109586450686361 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 33801956577382884354898591649445684025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (33801956577382884354898591649445684025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 33801956577382884354898591649445684025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2163325220952504598713509865564523777600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1470857149378158049500984205133109586450686361 : Int) * 1 * (2163325220952504598713509865564523777600000000 : Int) = (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082F04LogArgument / pow2z (6 : Int)) = N3.frac (1470857149378158049500984205133109586450686361) (2163325220952504598713509865564523777600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2163325220952504598713509865564523777600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163325220952504598713509865564523777599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1470857149378158049500984205133109586450686361 : Int) * 3 ≤ (4 : Int) * 2163325220952504598713509865564523777600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4240729435675544246351086846858766351047940917 rfl
  have hBridge42 : (q11EdgeS004G022082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2163325220952504598713509865564523777600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163325220952504598713509865564523777599999999 rfl
  have hInt45 : (2 : Int) * 2163325220952504598713509865564523777600000000 ≤ (1470857149378158049500984205133109586450686361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85921006229464951075932884270281204152059083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G022082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1470857149378158049500984205133109586450686361 : Int) - (Nat.log2 33801956577382884354898591649445684025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G022082F04LogDown_exact : rdn (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK) = q11EdgeS004G022082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogArgument = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2163325220952504598713509865564523777600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1470857149378158049500984205133109586450686361 : Int) * 1 * (2163325220952504598713509865564523777600000000 : Int) = (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK) = N3.frac (1470857149378158049500984205133109586450686361) (2163325220952504598713509865564523777600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2163325220952504598713509865564523777600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747564223296 : Int) * 2163325220952504598713509865564523777600000000 ≤ (1470857149378158049500984205133109586450686361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739057544291164427194221777316512165951963136 rfl
  have hInt18 : (1470857149378158049500984205133109586450686361 : Int) * 1099511627776 < ((747564223296 : Int)+1) * 2163325220952504598713509865564523777600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1424267676661340171519288088248011611648036863 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK)) = N3.frac (747564223296) 1099511627776 := root129_rdn_cert (747564223296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F04LogDown = N3.frac (11680690989) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747564223296 : Int) * 17179869184 = (11680690989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK)) = q11EdgeS004G022082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F04LogUp_exact : rup (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK) = q11EdgeS004G022082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G022082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G022082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogArgument = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := rfl
  have hInt10 : (33801956577382884354898591649445684025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2163325220952504598713509865564523777600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1470857149378158049500984205133109586450686361 : Int) * 1 * (2163325220952504598713509865564523777600000000 : Int) = (1470857149378158049500984205133109586450686361 : Int) * 33801956577382884354898591649445684025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK) = N3.frac (1470857149378158049500984205133109586450686361) (2163325220952504598713509865564523777600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2163325220952504598713509865564523777600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747564223297 : Int)-1) * 2163325220952504598713509865564523777600000000 < (1470857149378158049500984205133109586450686361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739057544291164427194221777316512165951963135 rfl
  have hInt18 : (1470857149378158049500984205133109586450686361 : Int) * 1099511627776 ≤ (747564223297 : Int) * 2163325220952504598713509865564523777600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1424267676661340171519288088248011611648036864 rfl
  have hBridge19 : (rup (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK)) = N3.frac (747564223297) 1099511627776 := root129_rup_cert (747564223297 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082F04LogUp = N3.frac (747564223297) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747564223297 : Int) * 1099511627776 = (747564223297 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082F04LogArgument / pow2z q11EdgeS004G022082F04LogK)) = q11EdgeS004G022082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082F04LogY_exact : logCoordinate q11EdgeS004G022082F04LogDown = q11EdgeS004G022082F04LogY := by
  have hBridge1 : q11EdgeS004G022082F04LogDown = N3.frac (11680690989) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11680690989 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-5499178195 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082F04LogDown - (1 : Rat)) = N3.frac (-5499178195) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((11680690989 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (28860560173 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082F04LogDown + (1 : Rat)) = N3.frac (28860560173) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5499178195 : Int) * 17179869184 * (28860560173 : Int) = (-5499178195 : Int) * 17179869184 * (28860560173 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082F04LogDown - (1 : Rat)) / (q11EdgeS004G022082F04LogDown + (1 : Rat))) = N3.frac (-5499178195) (28860560173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082F04LogDown = ((q11EdgeS004G022082F04LogDown - (1 : Rat)) / (q11EdgeS004G022082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082F04LogDown = N3.frac (-5499178195) (28860560173) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt23 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5499178195 : Int) * 28860560173 = (-5499178195 : Int) * 28860560173 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082F04LogDown = q11EdgeS004G022082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082F04LogH0 : Rat := ((40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076 : Rat) / 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251)
def q11EdgeS004G022082F04LogH1 : Rat := ((16238956156976184666474073383459703838910990167897704686388331322493696135217833862753 : Rat) / 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419)
def q11EdgeS004G022082F04LogH2 : Rat := ((58735674341593998798171991585119730887078579016954719013178443936 : Rat) / 286044589110788727843584224540570247562718641034374881162576984055)
def q11EdgeS004G022082F04LogH3 : Rat := ((70680926439726294758258019765343871506145759 : Rat) / 480786494849179543499865399030105912244753413)
def q11EdgeS004G022082F04LogH4 : Rat := ((9434419915876162811444 : Rat) / 82460261416436025202971)
def q11EdgeS004G022082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F04LogP1 : Rat := ((30240960820363458025 : Rat) / 832931933499353789929)
def q11EdgeS004G022082F04LogP2 : Rat := ((914515711338757712187611262735936900625 : Rat) / 693775605842971924242230013030455861825041)
def q11EdgeS004G022082F04LogP3 : Rat := ((27655833796202189796013043669813421436814618234925783765625 : Rat) / 577867856789472177461786312203172217298421497039141174065812089)
def q11EdgeS004G022082F04LogP4 : Rat := ((836338986285434021150730146231710748107328113919565485898852799201531125390625 : Rat) / 481324591262782739188936252739372774255260723941810742910307329830571989711294651681)
def q11EdgeS004G022082F04LogP5 : Rat := ((25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625 : Rat) / 400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649)
def q11EdgeS004G022082F04LogP6 : Rat := ((764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625 : Rat) / 333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921)
theorem q11EdgeS004G022082F04LogH6_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 6 0 = q11EdgeS004G022082F04LogH6 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082F04LogH5_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 5 1 = q11EdgeS004G022082F04LogH5 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 832931933499353789929 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH6)) = q11EdgeS004G022082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 5 0 q11EdgeS004G022082F04LogH6 q11EdgeS004G022082F04LogH5 q11EdgeS004G022082F04LogH6_exact hBridge32
theorem q11EdgeS004G022082F04LogH4_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 4 2 = q11EdgeS004G022082F04LogH4 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH4 = N3.frac (9434419915876162811444) (82460261416436025202971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9162251268492891689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (1 : Int) * (9162251268492891689219 : Int) = (30240960820363458025 : Int) * 832931933499353789929 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH5) = N3.frac (30240960820363458025) (9162251268492891689219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9162251268492891689219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82460261416436025202971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9162251268492891689219 + (30240960820363458025 : Int) * 9) * (82460261416436025202971 : Int) = (9434419915876162811444 : Int) * 9 * 9162251268492891689219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH5)) = N3.frac (9434419915876162811444) (82460261416436025202971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82460261416436025202971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82460261416436025202971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9434419915876162811444 : Int) * 82460261416436025202971 = (9434419915876162811444 : Int) * 82460261416436025202971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH5)) = q11EdgeS004G022082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 4 1 q11EdgeS004G022082F04LogH5 q11EdgeS004G022082F04LogH4 q11EdgeS004G022082F04LogH5_exact hBridge32
theorem q11EdgeS004G022082F04LogH3_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 3 3 = q11EdgeS004G022082F04LogH3 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH3 = N3.frac (70680926439726294758258019765343871506145759) (480786494849179543499865399030105912244753413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH4 = N3.frac (9434419915876162811444) (82460261416436025202971) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82460261416436025202971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68683784978454220499980771290015130320679059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (9434419915876162811444 : Int) * (68683784978454220499980771290015130320679059 : Int) = (285305923038867751182464067904105883638100 : Int) * 832931933499353789929 * 82460261416436025202971 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH4) = N3.frac (285305923038867751182464067904105883638100) (68683784978454220499980771290015130320679059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68683784978454220499980771290015130320679059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480786494849179543499865399030105912244753413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68683784978454220499980771290015130320679059 + (285305923038867751182464067904105883638100 : Int) * 7) * (480786494849179543499865399030105912244753413 : Int) = (70680926439726294758258019765343871506145759 : Int) * 7 * 68683784978454220499980771290015130320679059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH4)) = N3.frac (70680926439726294758258019765343871506145759) (480786494849179543499865399030105912244753413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480786494849179543499865399030105912244753413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480786494849179543499865399030105912244753413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70680926439726294758258019765343871506145759 : Int) * 480786494849179543499865399030105912244753413 = (70680926439726294758258019765343871506145759 : Int) * 480786494849179543499865399030105912244753413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH4)) = q11EdgeS004G022082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 3 2 q11EdgeS004G022082F04LogH4 q11EdgeS004G022082F04LogH3 q11EdgeS004G022082F04LogH4_exact hBridge32
theorem q11EdgeS004G022082F04LogH2_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 2 4 = q11EdgeS004G022082F04LogH2 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH2 = N3.frac (58735674341593998798171991585119730887078579016954719013178443936) (286044589110788727843584224540570247562718641034374881162576984055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH3 = N3.frac (70680926439726294758258019765343871506145759) (480786494849179543499865399030105912244753413) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480786494849179543499865399030105912244753413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57208917822157745568716844908114049512543728206874976232515396811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (70680926439726294758258019765343871506145759 : Int) * (57208917822157745568716844908114049512543728206874976232515396811 : Int) = (305351303887250645891029335401136274906970162015948556132609425 : Int) * 832931933499353789929 * 480786494849179543499865399030105912244753413 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH3) = N3.frac (305351303887250645891029335401136274906970162015948556132609425) (57208917822157745568716844908114049512543728206874976232515396811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57208917822157745568716844908114049512543728206874976232515396811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286044589110788727843584224540570247562718641034374881162576984055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57208917822157745568716844908114049512543728206874976232515396811 + (305351303887250645891029335401136274906970162015948556132609425 : Int) * 5) * (286044589110788727843584224540570247562718641034374881162576984055 : Int) = (58735674341593998798171991585119730887078579016954719013178443936 : Int) * 5 * 57208917822157745568716844908114049512543728206874976232515396811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH3)) = N3.frac (58735674341593998798171991585119730887078579016954719013178443936) (286044589110788727843584224540570247562718641034374881162576984055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286044589110788727843584224540570247562718641034374881162576984055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286044589110788727843584224540570247562718641034374881162576984055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58735674341593998798171991585119730887078579016954719013178443936 : Int) * 286044589110788727843584224540570247562718641034374881162576984055 = (58735674341593998798171991585119730887078579016954719013178443936 : Int) * 286044589110788727843584224540570247562718641034374881162576984055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH3)) = q11EdgeS004G022082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 2 3 q11EdgeS004G022082F04LogH3 q11EdgeS004G022082F04LogH2 q11EdgeS004G022082F04LogH3_exact hBridge32
theorem q11EdgeS004G022082F04LogH1_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 1 5 = q11EdgeS004G022082F04LogH1 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH1 = N3.frac (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753) (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH2 = N3.frac (58735674341593998798171991585119730887078579016954719013178443936) (286044589110788727843584224540570247562718641034374881162576984055) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286044589110788727843584224540570247562718641034374881162576984055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (58735674341593998798171991585119730887078579016954719013178443936 : Int) * (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) = (355244645304354273239177043060402288487386277817950170348189438084820474745110357280 : Int) * 832931933499353789929 * 286044589110788727843584224540570247562718641034374881162576984055 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH2) = N3.frac (355244645304354273239177043060402288487386277817950170348189438084820474745110357280) (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 + (355244645304354273239177043060402288487386277817950170348189438084820474745110357280 : Int) * 3) * (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) = (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753 : Int) * 3 * 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH2)) = N3.frac (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753) (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753 : Int) * 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 = (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753 : Int) * 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH2)) = q11EdgeS004G022082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 1 4 q11EdgeS004G022082F04LogH2 q11EdgeS004G022082F04LogH1 q11EdgeS004G022082F04LogH2_exact hBridge32
theorem q11EdgeS004G022082F04LogH0_exact : hsum (q11EdgeS004G022082F04LogY ^ 2) 0 6 = q11EdgeS004G022082F04LogH0 := by
  have hBridge1 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt2 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge6 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge8 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082F04LogH0 = N3.frac (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076) (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082F04LogH1 = N3.frac (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753) (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419) := rfl
  have hInt19 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30240960820363458025 : Int) * (16238956156976184666474073383459703838910990167897704686388331322493696135217833862753 : Int) * (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) = (491081636906716749104803374785921690266968176759175215826218432976058596807627132881039137177994326442825 : Int) * 832931933499353789929 * 47651134535015491179704689021197904651270811670239263548120425653226626981418170516419 := rfl
  have hBridge23 : ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH1) = N3.frac (491081636906716749104803374785921690266968176759175215826218432976058596807627132881039137177994326442825) (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 + (491081636906716749104803374785921690266968176759175215826218432976058596807627132881039137177994326442825 : Int) * 1) * (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) = (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076 : Int) * 1 * 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH1)) = N3.frac (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076) (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076 : Int) * 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 = (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076 : Int) * 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082F04LogY ^ 2) * q11EdgeS004G022082F04LogH1)) = q11EdgeS004G022082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 0 5 q11EdgeS004G022082F04LogH1 q11EdgeS004G022082F04LogH0 q11EdgeS004G022082F04LogH1_exact hBridge32
theorem q11EdgeS004G022082F04LogP0_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F04LogP0 := by
  have hBridge1 : q11EdgeS004G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082F04LogP1_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F04LogP1 := by
  have hBridge1 : q11EdgeS004G022082F04LogP1 = N3.frac (30240960820363458025) (832931933499353789929) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30240960820363458025 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 1 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP0 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30240960820363458025 : Int) * 832931933499353789929 = (30240960820363458025 : Int) * 832931933499353789929 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP0 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 0 q11EdgeS004G022082F04LogP0 q11EdgeS004G022082F04LogP1 q11EdgeS004G022082F04LogP0_exact hBridge19
theorem q11EdgeS004G022082F04LogP2_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F04LogP2 := by
  have hBridge1 : q11EdgeS004G022082F04LogP2 = N3.frac (914515711338757712187611262735936900625) (693775605842971924242230013030455861825041) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP1 = N3.frac (30240960820363458025) (832931933499353789929) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (693775605842971924242230013030455861825041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30240960820363458025 : Int) * (30240960820363458025 : Int) * (693775605842971924242230013030455861825041 : Int) = (914515711338757712187611262735936900625 : Int) * 832931933499353789929 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP1 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (914515711338757712187611262735936900625) (693775605842971924242230013030455861825041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (693775605842971924242230013030455861825041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (693775605842971924242230013030455861825041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (914515711338757712187611262735936900625 : Int) * 693775605842971924242230013030455861825041 = (914515711338757712187611262735936900625 : Int) * 693775605842971924242230013030455861825041 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP1 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 1 q11EdgeS004G022082F04LogP1 q11EdgeS004G022082F04LogP2 q11EdgeS004G022082F04LogP1_exact hBridge19
theorem q11EdgeS004G022082F04LogP3_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F04LogP3 := by
  have hBridge1 : q11EdgeS004G022082F04LogP3 = N3.frac (27655833796202189796013043669813421436814618234925783765625) (577867856789472177461786312203172217298421497039141174065812089) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP2 = N3.frac (914515711338757712187611262735936900625) (693775605842971924242230013030455861825041) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (693775605842971924242230013030455861825041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (577867856789472177461786312203172217298421497039141174065812089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (914515711338757712187611262735936900625 : Int) * (30240960820363458025 : Int) * (577867856789472177461786312203172217298421497039141174065812089 : Int) = (27655833796202189796013043669813421436814618234925783765625 : Int) * 693775605842971924242230013030455861825041 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP2 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (27655833796202189796013043669813421436814618234925783765625) (577867856789472177461786312203172217298421497039141174065812089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (577867856789472177461786312203172217298421497039141174065812089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (577867856789472177461786312203172217298421497039141174065812089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27655833796202189796013043669813421436814618234925783765625 : Int) * 577867856789472177461786312203172217298421497039141174065812089 = (27655833796202189796013043669813421436814618234925783765625 : Int) * 577867856789472177461786312203172217298421497039141174065812089 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP2 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 2 q11EdgeS004G022082F04LogP2 q11EdgeS004G022082F04LogP3 q11EdgeS004G022082F04LogP2_exact hBridge19
theorem q11EdgeS004G022082F04LogP4_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F04LogP4 := by
  have hBridge1 : q11EdgeS004G022082F04LogP4 = N3.frac (836338986285434021150730146231710748107328113919565485898852799201531125390625) (481324591262782739188936252739372774255260723941810742910307329830571989711294651681) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP3 = N3.frac (27655833796202189796013043669813421436814618234925783765625) (577867856789472177461786312203172217298421497039141174065812089) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (577867856789472177461786312203172217298421497039141174065812089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (481324591262782739188936252739372774255260723941810742910307329830571989711294651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27655833796202189796013043669813421436814618234925783765625 : Int) * (30240960820363458025 : Int) * (481324591262782739188936252739372774255260723941810742910307329830571989711294651681 : Int) = (836338986285434021150730146231710748107328113919565485898852799201531125390625 : Int) * 577867856789472177461786312203172217298421497039141174065812089 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP3 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (836338986285434021150730146231710748107328113919565485898852799201531125390625) (481324591262782739188936252739372774255260723941810742910307329830571989711294651681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (481324591262782739188936252739372774255260723941810742910307329830571989711294651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (481324591262782739188936252739372774255260723941810742910307329830571989711294651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (836338986285434021150730146231710748107328113919565485898852799201531125390625 : Int) * 481324591262782739188936252739372774255260723941810742910307329830571989711294651681 = (836338986285434021150730146231710748107328113919565485898852799201531125390625 : Int) * 481324591262782739188936252739372774255260723941810742910307329830571989711294651681 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP3 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 3 q11EdgeS004G022082F04LogP3 q11EdgeS004G022082F04LogP4 q11EdgeS004G022082F04LogP3_exact hBridge19
theorem q11EdgeS004G022082F04LogP5_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F04LogP5 := by
  have hBridge1 : q11EdgeS004G022082F04LogP5 = N3.frac (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625) (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP4 = N3.frac (836338986285434021150730146231710748107328113919565485898852799201531125390625) (481324591262782739188936252739372774255260723941810742910307329830571989711294651681) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (481324591262782739188936252739372774255260723941810742910307329830571989711294651681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (836338986285434021150730146231710748107328113919565485898852799201531125390625 : Int) * (30240960820363458025 : Int) * (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 : Int) = (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625 : Int) * 481324591262782739188936252739372774255260723941810742910307329830571989711294651681 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP4 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625) (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625 : Int) * 400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 = (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625 : Int) * 400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP4 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 4 q11EdgeS004G022082F04LogP4 q11EdgeS004G022082F04LogP5 q11EdgeS004G022082F04LogP4_exact hBridge19
theorem q11EdgeS004G022082F04LogP6_exact : (q11EdgeS004G022082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F04LogP6 := by
  have hBridge1 : q11EdgeS004G022082F04LogP6 = N3.frac (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625) (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921) := rfl
  have hBridge2 : q11EdgeS004G022082F04LogP5 = N3.frac (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625) (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649) := rfl
  have hBridge3 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hInt4 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge8 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge10 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge9.trans hBridge8
  have hInt11 : (400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25291694516800301686500087602181287981343937428804438454803650263963792435111907900123003916015625 : Int) * (30240960820363458025 : Int) * (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 : Int) = (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625 : Int) * 400910622441295796744772925988901579459396153314515204578811752394955922354929126669422408227135300720649 * 832931933499353789929 := rfl
  have hBridge15 : (q11EdgeS004G022082F04LogP5 * (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625) (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625 : Int) * 333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 = (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625 : Int) * 333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 := rfl
  have hBridge19 : (q11EdgeS004G022082F04LogP5 * (q11EdgeS004G022082F04LogY ^ 2)) = q11EdgeS004G022082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04LogY ^ 2) 5 q11EdgeS004G022082F04LogP5 q11EdgeS004G022082F04LogP6 q11EdgeS004G022082F04LogP5_exact hBridge19
def q11EdgeS004G022082F04LogPositive : QI := ⟨((2074273719651 : Rat) / 549755813888), ((259284215081 : Rat) / 68719476736)⟩
theorem q11EdgeS004G022082F04LogPositive_exact : logPos q11EdgeS004G022082F04LogArgument q11EdgeS004G022082F04LogK = q11EdgeS004G022082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082F04LogArgument q11EdgeS004G022082F04LogK q11EdgeS004G022082F04LogDown q11EdgeS004G022082F04LogUp q11EdgeS004G022082F04LogY q11EdgeS004G022082F04LogH0 q11EdgeS004G022082F04LogP6 q11EdgeS004G022082F04LogPositive
    q11EdgeS004G022082F04LogDown_exact q11EdgeS004G022082F04LogUp_exact q11EdgeS004G022082F04LogY_exact q11EdgeS004G022082F04LogH0_exact q11EdgeS004G022082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04LogDown = N3.frac (11680690989) (17179869184) := rfl
  have hBridge5 : q11EdgeS004G022082F04LogUp = N3.frac (747564223297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F04LogY = N3.frac (-5499178195) (28860560173) := rfl
  have hBridge7 : q11EdgeS004G022082F04LogH0 = N3.frac (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076) (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251) := rfl
  have hBridge8 : q11EdgeS004G022082F04LogP6 = N3.frac (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625) (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (11680690989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11680690988 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (28860560173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28860560172 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5499178195 : Int) * 1 < (0 : Int) * 28860560173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5499178194 rfl
  have hBridge16 : q11EdgeS004G022082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G022082F04LogY) = N3.frac (5499178195) (28860560173) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5499178195) (28860560173))
  have hInt18 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5499178195 : Int) * (40181233258595000626837323047687178056747187354896180469128581920076694909945610673153857551664389097787076 : Int) * (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) = (-220963761783874423783115138716012274750746605329624802124616768346156993376440390849766965328248894484546411092007820 : Int) * 28860560173 * 39690151621688283877732519672901256366480219178137005253302363487100636313137983540272818414486394771344251 := rfl
  have hBridge22 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0) = N3.frac (-220963761783874423783115138716012274750746605329624802124616768346156993376440390849766965328248894484546411092007820) (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-220963761783874423783115138716012274750746605329624802124616768346156993376440390849766965328248894484546411092007820 : Int) * (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) = (-441927523567748847566230277432024549501493210659249604249233536692313986752880781699533930656497788969092822184015640 : Int) * 1 * 1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) = N3.frac (-441927523567748847566230277432024549501493210659249604249233536692313986752880781699533930656497788969092822184015640) (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9637443220291473557984537442007461413610001731391149258579406219517854263936224732851519570675818453509511142437372686983553473783858333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5499178195 : Int) * (764845142963159224403608639074511567383174699350662067097415367737528691416562607793043949304295690393194804931640625 : Int) * (9637443220291473557984537442007461413610001731391149258579406219517854263936224732851519570675818453509511142437372686983553473783858333 : Int) = (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 28860560173 * 333931259910457925746254275312241750838936556887847114435127226299172438586756211845601572574709097747404666858036203058543921 := rfl
  have hBridge32 : ((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) = N3.frac (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875) (9637443220291473557984537442007461413610001731391149258579406219517854263936224732851519570675818453509511142437372686983553473783858333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (28860560173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5499178195 : Int) * (-5499178195 : Int) * (832931933499353789929 : Int) = (30240960820363458025 : Int) * 28860560173 * 28860560173 := rfl
  have hBridge37 : (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) = N3.frac (30240960820363458025) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G022082F04LogY ^ 2) = (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogY) := pow_two q11EdgeS004G022082F04LogY
  have hBridge39 : (q11EdgeS004G022082F04LogY ^ 2) = N3.frac (30240960820363458025) (832931933499353789929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 832931933499353789929 - (30240960820363458025 : Int) * 1) * (832931933499353789929 : Int) = (802690972678990331904 : Int) * 1 * 832931933499353789929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2)) = N3.frac (802690972678990331904) (832931933499353789929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9637443220291473557984537442007461413610001731391149258579406219517854263936224732851519570675818453509511142437372686983553473783858333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (832931933499353789929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (9287540027591348802960997396459492198745750933039413894435422944625267942340145432558804727345114530780016839882144561615489583607185408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (802690972678990331904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 832931933499353789929 * (9287540027591348802960997396459492198745750933039413894435422944625267942340145432558804727345114530780016839882144561615489583607185408 : Int) = (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 9637443220291473557984537442007461413610001731391149258579406219517854263936224732851519570675818453509511142437372686983553473783858333 * (802690972678990331904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))) = N3.frac (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875) (9287540027591348802960997396459492198745750933039413894435422944625267942340145432558804727345114530780016839882144561615489583607185408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (9287540027591348802960997396459492198745750933039413894435422944625267942340145432558804727345114530780016839882144561615489583607185408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * (4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 : Int) = (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 1 * 9287540027591348802960997396459492198745750933039413894435422944625267942340145432558804727345114530780016839882144561615489583607185408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2)))) = N3.frac (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875) (4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G022082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G022082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G022082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G022082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747564223297 : Int) * 17179869184 - (11680690989 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747564223296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11680690989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (747564223296 : Int) = (1 : Int) * 1099511627776 * (11680690989 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) / q11EdgeS004G022082F04LogDown) = N3.frac (1) (747564223296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-441927523567748847566230277432024549501493210659249604249233536692313986752880781699533930656497788969092822184015640 : Int) * 4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 - (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423) * (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) = (-5374715675439479595319076382533789041071083192767827678036934756092032514151085435341787050852537941557713170774807213718901795472863785 : Int) * 1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 * 4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) = N3.frac (-5374715675439479595319076382533789041071083192767827678036934756092032514151085435341787050852537941557713170774807213718901795472863785) (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G022082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5374715675439479595319076382533789041071083192767827678036934756092032514151085435341787050852537941557713170774807213718901795472863785 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) * (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Int) = (25064455978738661390043133392292345166947099680423929185687343955927095433200500710860255680642676470010517109587119484577472538281999388259381427003587 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogK : Rat) * L2.lo)) = N3.frac (25064455978738661390043133392292345166947099680423929185687343955927095433200500710860255680642676470010517109587119484577472538281999388259381427003587) (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-441927523567748847566230277432024549501493210659249604249233536692313986752880781699533930656497788969092822184015640 : Int) * 4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 + (4206019732734662895153436507312178991628827516544841498195733531120124263024844754627844358690868280442727847667356590576171875 : Int) * 1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423) * (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) = (-5374715650203361198911099011613169997198009242994862578767885766917631327430339857192718523085471789412503488118440127714762252015832535 : Int) * 1145480009153228248702405158818672986852101705804851646150949968382586023621907644415927244687587051188213332083115423 * 4643770013795674401480498698229746099372875466519706947217711472312633971170072716279402363672557265390008419941072280807744791803592704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) = N3.frac (-5374715650203361198911099011613169997198009242994862578767885766917631327430339857192718523085471789412503488118440127714762252015832535) (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747564223296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5374715650203361198911099011613169997198009242994862578767885766917631327430339857192718523085471789412503488118440127714762252015832535 : Int) * 747564223296 + (1 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) * (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) = (-5374715650184725595965891072291199601009873309386345855982667391242062788060887429210283762472218741922167972504779316343670705441672663 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 * 747564223296 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) / q11EdgeS004G022082F04LogDown)) = N3.frac (-5374715650184725595965891072291199601009873309386345855982667391242062788060887429210283762472218741922167972504779316343670705441672663) (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G022082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5374715650184725595965891072291199601009873309386345855982667391242062788060887429210283762472218741922167972504779316343670705441672663 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112) * (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Int) = (25064455990781066518253569817735475459499980377650271030171186387590286489995676650722092447773232819063220223532190670715745415779734613486040918662973 : Int) * 13931310041387023204441496094689238298118626399559120841653134416937901913510218148838207091017671796170025259823216842423234375410778112 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) / q11EdgeS004G022082F04LogDown)) + ((q11EdgeS004G022082F04LogK : Rat) * L2.hi)) = N3.frac (25064455990781066518253569817735475459499980377650271030171186387590286489995676650722092447773232819063220223532190670715745415779734613486040918662973) (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4148547439302 : Int) * 6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 ≤ (25064455978738661390043133392292345166947099680423929185687343955927095433200500710860255680642676470010517109587119484577472538281999388259381427003587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258875826669126513965773279728515092883160294276036129393427565247786934026340819763539466146128512401471056342131435218537296396696107575664560832512 rfl
  have hInt115 : (25064455978738661390043133392292345166947099680423929185687343955927095433200500710860255680642676470010517109587119484577472538281999388259381427003587 : Int) * 1099511627776 < ((4148547439302 : Int)+1) * 6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6384090463512521361076901783733379084610233794258853493129467492877662205335144732470255266432946250023963656937219247241882537459303892424335439167487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogK : Rat) * L2.lo))) = N3.frac (4148547439302) 1099511627776 := root129_rdn_cert (4148547439302 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4148547441296 : Int)-1) * 6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 < (25064455990781066518253569817735475459499980377650271030171186387590286489995676650722092447773232819063220223532190670715745415779734613486040918662973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591524351351843564253421881846365313813671578492857010356818560577215648384463586734101491479363425119312413683720242408107663807052332867860769538047 rfl
  have hInt119 : (25064455990781066518253569817735475459499980377650271030171186387590286489995676650722092447773232819063220223532190670715745415779734613486040918662973 : Int) * 1099511627776 ≤ (4148547441296 : Int) * 6642966290181647875042675063461894177493394088534889622522895058125449139361485552233794732579074762425434713279350682460419833856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5051441938829804310789253181615528863679722510042032612166076497548233490977021965499693241099711337306122299595630440052312170048947667132139230461952 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) / q11EdgeS004G022082F04LogDown)) + ((q11EdgeS004G022082F04LogK : Rat) * L2.hi))) = N3.frac (4148547441296) 1099511627776 := root129_rup_cert (4148547441296 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G022082F04LogPositive.lo = N3.frac (2074273719651) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G022082F04LogPositive.hi = N3.frac (259284215081) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4148547439302 : Int) * 549755813888 = (2074273719651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogK : Rat) * L2.lo))) = q11EdgeS004G022082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4148547441296 : Int) * 68719476736 = (259284215081 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G022082F04LogY * q11EdgeS004G022082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G022082F04LogY) * q11EdgeS004G022082F04LogP6) / ((1 : Rat) - (q11EdgeS004G022082F04LogY ^ 2))))) + ((q11EdgeS004G022082F04LogUp - q11EdgeS004G022082F04LogDown) / q11EdgeS004G022082F04LogDown)) + ((q11EdgeS004G022082F04LogK : Rat) * L2.hi))) = q11EdgeS004G022082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G022082F04LogValue : QI := ⟨((2074273719651 : Rat) / 549755813888), ((259284215081 : Rat) / 68719476736)⟩
theorem q11EdgeS004G022082F04LogValue_exact : logI q11EdgeS004G022082F04LogArgument = q11EdgeS004G022082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082F04LogArgument q11EdgeS004G022082F04LogK q11EdgeS004G022082F04LogPositive q11EdgeS004G022082F04LogValue q11EdgeS004G022082F04LogK_exact q11EdgeS004G022082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04LogArgument = N3.frac (1470857149378158049500984205133109586450686361) (33801956577382884354898591649445684025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (33801956577382884354898591649445684025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33801956577382884354898591649445684024999999 rfl
  have hInt7 : (0 : Int) * 33801956577382884354898591649445684025000000 < (1470857149378158049500984205133109586450686361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1470857149378158049500984205133109586450686360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F04LogPositive.lo = N3.frac (2074273719651) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G022082F04LogPositive.hi = N3.frac (259284215081) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G022082F04LogValue.lo = N3.frac (2074273719651) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G022082F04LogValue.hi = N3.frac (259284215081) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2074273719651 : Int) * 549755813888 = (2074273719651 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G022082F04LogPositive.lo = q11EdgeS004G022082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259284215081 : Int) * 68719476736 = (259284215081 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G022082F04LogPositive.hi = q11EdgeS004G022082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082F04AtanMagnitude : Rat := ((38072498003779380003269 : Rat) / 4619745136950000000000)
def q11EdgeS004G022082F04AtanReduced : Rat := ((4619745136950000000000 : Rat) / 38072498003779380003269)
def q11EdgeS004G022082F04AtanRatio : Rat := ((4619745136950000000000 : Rat) / 38072498003779380003269)
def q11EdgeS004G022082F04AtanDown : Rat := ((33353889039 : Rat) / 274877906944)
def q11EdgeS004G022082F04AtanUp : Rat := ((133415556157 : Rat) / 1099511627776)
def q11EdgeS004G022082F04AtanIndex : Nat := 0
theorem q11EdgeS004G022082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082F04AtanArgument = q11EdgeS004G022082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082F04AtanArgument = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (0 : Int) * 4619745136950000000000 ≤ (38072498003779380003269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38072498003779380003269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082F04AtanMagnitude = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38072498003779380003269 : Int) * 4619745136950000000000 = (38072498003779380003269 : Int) * 4619745136950000000000 := rfl
  have hBridge11 : q11EdgeS004G022082F04AtanArgument = q11EdgeS004G022082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082F04AtanMagnitude = q11EdgeS004G022082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G022082F04AtanMagnitude = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt5 : (1 : Int) * 4619745136950000000000 < (38072498003779380003269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33452752866829380003268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4619745136950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4619745136950000000000 * (38072498003779380003269 : Int) = (4619745136950000000000 : Int) * 1 * (38072498003779380003269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082F04AtanMagnitude) = N3.frac (4619745136950000000000) (38072498003779380003269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082F04AtanReduced = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hInt14 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4619745136950000000000 : Int) * 38072498003779380003269 = (4619745136950000000000 : Int) * 38072498003779380003269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082F04AtanMagnitude) = q11EdgeS004G022082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082F04AtanIndex_exact : atIdx q11EdgeS004G022082F04AtanReduced = q11EdgeS004G022082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G022082F04AtanReduced = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (38072498003779380003269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38072498003779380003268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4619745136950000000000 : Int) * 8 < (1 : Int) * 38072498003779380003269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114536908179380003268 rfl
  have hBridge13 : q11EdgeS004G022082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G022082F04AtanIndex]
theorem q11EdgeS004G022082F04AtanRatio_exact : (q11EdgeS004G022082F04AtanReduced - (q11EdgeS004G022082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082F04AtanReduced * ((q11EdgeS004G022082F04AtanIndex : Rat) / 4)) = q11EdgeS004G022082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G022082F04AtanReduced = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G022082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G022082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G022082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4619745136950000000000 : Int) * 1 - (0 : Int) * 38072498003779380003269) * (38072498003779380003269 : Int) = (4619745136950000000000 : Int) * 38072498003779380003269 * 1 := rfl
  have hBridge16 : (q11EdgeS004G022082F04AtanReduced - ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4619745136950000000000) (38072498003779380003269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4619745136950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 38072498003779380003269 * 1 := rfl
  have hBridge22 : (q11EdgeS004G022082F04AtanReduced * ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082F04AtanReduced * ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4619745136950000000000 : Int) * 1 * (38072498003779380003269 : Int) = (4619745136950000000000 : Int) * 38072498003779380003269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F04AtanReduced - ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F04AtanReduced * ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4619745136950000000000) (38072498003779380003269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082F04AtanRatio = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hInt35 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (38072498003779380003269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4619745136950000000000 : Int) * 38072498003779380003269 = (4619745136950000000000 : Int) * 38072498003779380003269 := rfl
  have hBridge38 : ((q11EdgeS004G022082F04AtanReduced - ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082F04AtanReduced * ((q11EdgeS004G022082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082F04AtanDown_exact : rdn q11EdgeS004G022082F04AtanRatio = q11EdgeS004G022082F04AtanDown := by
  have hBridge1 : q11EdgeS004G022082F04AtanRatio = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hInt2 : 0 < (38072498003779380003269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (133415556156 : Int) * 38072498003779380003269 ≤ (4619745136950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15728770862201266926036 rfl
  have hInt4 : (4619745136950000000000 : Int) * 1099511627776 < ((133415556156 : Int)+1) * 38072498003779380003269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22343727141578113077232 rfl
  have hBridge5 : (rdn q11EdgeS004G022082F04AtanRatio) = N3.frac (133415556156) 1099511627776 := root129_rdn_cert (133415556156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133415556156 : Int) * 274877906944 = (33353889039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082F04AtanRatio) = q11EdgeS004G022082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082F04AtanUp_exact : rup q11EdgeS004G022082F04AtanRatio = q11EdgeS004G022082F04AtanUp := by
  have hBridge1 : q11EdgeS004G022082F04AtanRatio = N3.frac (4619745136950000000000) (38072498003779380003269) := rfl
  have hInt2 : 0 < (38072498003779380003269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((133415556157 : Int)-1) * 38072498003779380003269 < (4619745136950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15728770862201266926035 rfl
  have hInt4 : (4619745136950000000000 : Int) * 1099511627776 ≤ (133415556157 : Int) * 38072498003779380003269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22343727141578113077233 rfl
  have hBridge5 : (rup q11EdgeS004G022082F04AtanRatio) = N3.frac (133415556157) 1099511627776 := root129_rup_cert (133415556157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082F04AtanUp = N3.frac (133415556157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (133415556157 : Int) * 1099511627776 = (133415556157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082F04AtanRatio) = q11EdgeS004G022082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082F04AtanH0 : Rat := ((943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G022082F04AtanH1 : Rat := ((12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G022082F04AtanH2 : Rat := ((32869293130521227542228150195628913537856032408707468549671911119690237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G022082F04AtanH3 : Rat := ((62088409538011182178002170668935880939706440775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G022082F04AtanH4 : Rat := ((821124163758824238518807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G022082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082F04AtanP1 : Rat := ((1112481914025924343521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G022082F04AtanP2 : Rat := ((1237616009034784122599543229974994814677441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G022082F04AtanP3 : Rat := ((1376825426560142315851657291240671541783996526117965713293209761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G022082F04AtanP4 : Rat := ((1531693385819186854977636730194264558744478943281002517634158029841875520040874308481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G022082F04AtanP5 : Rat := ((1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G022082F04AtanP6 : Rat := ((1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G022082F04AtanH6_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 6 0 = q11EdgeS004G022082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082F04AtanH5_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 5 1 = q11EdgeS004G022082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1112481914025924343521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH6)) = q11EdgeS004G022082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 5 0 q11EdgeS004G022082F04AtanH6 q11EdgeS004G022082F04AtanH5 q11EdgeS004G022082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14f3422bf2b8361b : q11EdgeS004G022082F04AtanH4 = N3.frac (821124163758824238518807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanH4_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 4 2 = q11EdgeS004G022082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH4 = N3.frac (821124163758824238518807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_14f3422bf2b8361b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1112481914025924343521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1112481914025924343521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH5) = N3.frac (-1112481914025924343521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1112481914025924343521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821124163758824238518807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH5)) = N3.frac (821124163758824238518807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821124163758824238518807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821124163758824238518807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH5)) = q11EdgeS004G022082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 4 1 q11EdgeS004G022082F04AtanH5 q11EdgeS004G022082F04AtanH4 q11EdgeS004G022082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d64d69dbaa964ef0 : q11EdgeS004G022082F04AtanH3 = N3.frac (62088409538011182178002170668935880939706440775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanH3_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 3 3 = q11EdgeS004G022082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH3 = N3.frac (62088409538011182178002170668935880939706440775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d64d69dbaa964ef0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH4 = N3.frac (821124163758824238518807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_14f3422bf2b8361b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1112481914025924343521 : Int) * (821124163758824238518807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-101498420150150369794630283834557865876344383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH4) = N3.frac (-101498420150150369794630283834557865876344383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-101498420150150369794630283834557865876344383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62088409538011182178002170668935880939706440775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH4)) = N3.frac (62088409538011182178002170668935880939706440775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62088409538011182178002170668935880939706440775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62088409538011182178002170668935880939706440775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH4)) = q11EdgeS004G022082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 3 2 q11EdgeS004G022082F04AtanH4 q11EdgeS004G022082F04AtanH3 q11EdgeS004G022082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b3a513a07a32f467 : q11EdgeS004G022082F04AtanH2 = N3.frac (32869293130521227542228150195628913537856032408707468549671911119690237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanH2_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 2 4 = q11EdgeS004G022082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH2 = N3.frac (32869293130521227542228150195628913537856032408707468549671911119690237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b3a513a07a32f467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH3 = N3.frac (62088409538011182178002170668935880939706440775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d64d69dbaa964ef0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1112481914025924343521 : Int) * (62088409538011182178002170668935880939706440775 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-69072232681672136960322478315854290412985903972503349409547341468775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH3) = N3.frac (-69072232681672136960322478315854290412985903972503349409547341468775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-69072232681672136960322478315854290412985903972503349409547341468775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32869293130521227542228150195628913537856032408707468549671911119690237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH3)) = N3.frac (32869293130521227542228150195628913537856032408707468549671911119690237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32869293130521227542228150195628913537856032408707468549671911119690237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32869293130521227542228150195628913537856032408707468549671911119690237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH3)) = q11EdgeS004G022082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 2 3 q11EdgeS004G022082F04AtanH3 q11EdgeS004G022082F04AtanH2 q11EdgeS004G022082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9058f845b2d81be6 : q11EdgeS004G022082F04AtanH1 = N3.frac (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanH1_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 1 5 = q11EdgeS004G022082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH1 = N3.frac (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9058f845b2d81be6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH2 = N3.frac (32869293130521227542228150195628913537856032408707468549671911119690237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b3a513a07a32f467
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1112481914025924343521 : Int) * (32869293130521227542228150195628913537856032408707468549671911119690237 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-36566494134521421880215566146900057265762457697680302100239253240750876220585047451097904477 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH2) = N3.frac (-36566494134521421880215566146900057265762457697680302100239253240750876220585047451097904477) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-36566494134521421880215566146900057265762457697680302100239253240750876220585047451097904477 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH2)) = N3.frac (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH2)) = q11EdgeS004G022082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 1 4 q11EdgeS004G022082F04AtanH2 q11EdgeS004G022082F04AtanH1 q11EdgeS004G022082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb855741a6d31114 : q11EdgeS004G022082F04AtanH0 = N3.frac (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanH0_exact : hsum (-q11EdgeS004G022082F04AtanDown ^ 2) 0 6 = q11EdgeS004G022082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge8 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (-1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082F04AtanH0 = N3.frac (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb855741a6d31114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082F04AtanH1 = N3.frac (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9058f845b2d81be6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1112481914025924343521 : Int) * (12438442131816870025772978742161069300279757931889126397617907408300736177880398967736434122729 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4612513970101443436817484274323935231977693295325945505546304302492539446177129932754538834960200645763737623329603 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH1) = N3.frac (-4612513970101443436817484274323935231977693295325945505546304302492539446177129932754538834960200645763737623329603) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4612513970101443436817484274323935231977693295325945505546304302492539446177129932754538834960200645763737623329603 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH1)) = N3.frac (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082F04AtanDown ^ 2)) * q11EdgeS004G022082F04AtanH1)) = q11EdgeS004G022082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082F04AtanDown ^ 2) 0 5 q11EdgeS004G022082F04AtanH1 q11EdgeS004G022082F04AtanH0 q11EdgeS004G022082F04AtanH1_exact hBridge33
theorem q11EdgeS004G022082F04AtanP0_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_619247216f96a62e : q11EdgeS004G022082F04AtanP1 = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP1_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP1 = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_619247216f96a62e
  have hBridge2 : q11EdgeS004G022082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP0 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1112481914025924343521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1112481914025924343521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP0 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 0 q11EdgeS004G022082F04AtanP0 q11EdgeS004G022082F04AtanP1 q11EdgeS004G022082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e9ecd25d09edc0bf : q11EdgeS004G022082F04AtanP2 = N3.frac (1237616009034784122599543229974994814677441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP2_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP2 = N3.frac (1237616009034784122599543229974994814677441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e9ecd25d09edc0bf
  have hBridge2 : q11EdgeS004G022082F04AtanP1 = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_619247216f96a62e
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1112481914025924343521 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1237616009034784122599543229974994814677441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP1 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1237616009034784122599543229974994814677441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237616009034784122599543229974994814677441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1237616009034784122599543229974994814677441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP1 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 1 q11EdgeS004G022082F04AtanP1 q11EdgeS004G022082F04AtanP2 q11EdgeS004G022082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41fbf2bf30977f99 : q11EdgeS004G022082F04AtanP3 = N3.frac (1376825426560142315851657291240671541783996526117965713293209761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP3_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP3 = N3.frac (1376825426560142315851657291240671541783996526117965713293209761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41fbf2bf30977f99
  have hBridge2 : q11EdgeS004G022082F04AtanP2 = N3.frac (1237616009034784122599543229974994814677441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e9ecd25d09edc0bf
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1237616009034784122599543229974994814677441 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1376825426560142315851657291240671541783996526117965713293209761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP2 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1376825426560142315851657291240671541783996526117965713293209761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1376825426560142315851657291240671541783996526117965713293209761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1376825426560142315851657291240671541783996526117965713293209761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP2 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 2 q11EdgeS004G022082F04AtanP2 q11EdgeS004G022082F04AtanP3 q11EdgeS004G022082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f095edfd037dba60 : q11EdgeS004G022082F04AtanP4 = N3.frac (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP4_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP4 = N3.frac (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f095edfd037dba60
  have hBridge2 : q11EdgeS004G022082F04AtanP3 = N3.frac (1376825426560142315851657291240671541783996526117965713293209761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41fbf2bf30977f99
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1376825426560142315851657291240671541783996526117965713293209761 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP3 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP3 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 3 q11EdgeS004G022082F04AtanP3 q11EdgeS004G022082F04AtanP4 q11EdgeS004G022082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9fa68d8f5b97b257 : q11EdgeS004G022082F04AtanP5 = N3.frac (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP5_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP5 = N3.frac (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9fa68d8f5b97b257
  have hBridge2 : q11EdgeS004G022082F04AtanP4 = N3.frac (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f095edfd037dba60
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1531693385819186854977636730194264558744478943281002517634158029841875520040874308481 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP4 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP4 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 4 q11EdgeS004G022082F04AtanP4 q11EdgeS004G022082F04AtanP5 q11EdgeS004G022082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1e8d4e8d3efd6df : q11EdgeS004G022082F04AtanP6 = N3.frac (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanP6_exact : (q11EdgeS004G022082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G022082F04AtanP6 = N3.frac (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c1e8d4e8d3efd6df
  have hBridge2 : q11EdgeS004G022082F04AtanP5 = N3.frac (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9fa68d8f5b97b257
  have hBridge3 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33353889039 : Int) * (33353889039 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1112481914025924343521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082F04AtanDown ^ 2) = (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanDown) := pow_two q11EdgeS004G022082F04AtanDown
  have hBridge10 : (q11EdgeS004G022082F04AtanDown ^ 2) = N3.frac (1112481914025924343521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1703981189556977595851981926824544891500726679238794477244234660917372568854038559224829458168244767701601 : Int) * (1112481914025924343521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082F04AtanP5 * (q11EdgeS004G022082F04AtanDown ^ 2)) = N3.frac (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082F04AtanP5 * (q11EdgeS004G022082F04AtanDown ^ 2)) = q11EdgeS004G022082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082F04AtanDown ^ 2) 5 q11EdgeS004G022082F04AtanP5 q11EdgeS004G022082F04AtanP6 q11EdgeS004G022082F04AtanP5_exact hBridge19
def q11EdgeS004G022082F04AtanSeries : QI := ⟨((30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Rat) / (5005 * 2 ^ 494)), ((30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G022082F04AtanShifted : QI := ⟨((30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Rat) / (5005 * 2 ^ 494)), ((30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS004G022082F04AtanPositive : QI := ⟨((7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS004G022082F04AtanValue : QI := ⟨((1594342330377 : Rat) / 1099511627776), ((1594342330379 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a83fa7d7ed021472 : q11EdgeS004G022082F04AtanSeries.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fde01b1158b6fd9 : q11EdgeS004G022082F04AtanSeries.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanSeries_exact : atser q11EdgeS004G022082F04AtanRatio = q11EdgeS004G022082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082F04AtanRatio q11EdgeS004G022082F04AtanDown q11EdgeS004G022082F04AtanUp q11EdgeS004G022082F04AtanH0 q11EdgeS004G022082F04AtanP6 q11EdgeS004G022082F04AtanSeries
    q11EdgeS004G022082F04AtanDown_exact q11EdgeS004G022082F04AtanUp_exact q11EdgeS004G022082F04AtanH0_exact q11EdgeS004G022082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04AtanDown = N3.frac (33353889039) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G022082F04AtanUp = N3.frac (133415556157) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082F04AtanH0 = N3.frac (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb855741a6d31114
  have hBridge7 : q11EdgeS004G022082F04AtanP6 = N3.frac (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c1e8d4e8d3efd6df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (33353889039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33353889039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G022082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (33353889039 : Int) * (943498260130640712608646918135381771952753532900248864941959505737170140680474500404401242923208081961145748393428157 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (31469336276886947972324697539416840401615343686870136496759814529588856770120566440357359683694366363640072801221015265396271123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) = N3.frac (31469336276886947972324697539416840401615343686870136496759814529588856770120566440357359683694366363640072801221015265396271123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33353889039 : Int) * (1895648255222517841599928619644545127215333734972188654751011707860496788016194522467954952864116255539356338115821149945677121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) = N3.frac (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat)) = N3.frac (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31469336276886947972324697539416840401615343686870136496759814529588856770120566440357359683694366363640072801221015265396271123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) - ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat))) = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31469336276886947972324697539416840401615343686870136496759814529588856770120566440357359683694366363640072801221015265396271123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (63227241561665812342921797409944593794768380455615814141539924676968893958908057037435761931080208832055860398996464965657495571554976719 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30910825685426290920468320574350770228298088446129491351946027821700510442378473000649432236936565036055349586810033303798236367653972205098689557363279 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) + ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat))) = N3.frac (30910825685426290920468320574350770228298088446129491351946027821700510442378473000649432236936565036055349586810033303798236367653972205098689557363279) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((133415556157 : Int) * 274877906944 - (33353889039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G022082F04AtanUp - q11EdgeS004G022082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((30910825685426290920468320574350770228298088446129491351946027821700510442378473000649432236936565036055349586810033303798236367653972205098689557363279 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) + ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F04AtanUp - q11EdgeS004G022082F04AtanDown)) = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G022082F04AtanSeries.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a83fa7d7ed021472
  have hBridge52 : q11EdgeS004G022082F04AtanSeries.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fde01b1158b6fd9
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) - ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat))) = q11EdgeS004G022082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanH0) + ((q11EdgeS004G022082F04AtanDown * q11EdgeS004G022082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G022082F04AtanUp - q11EdgeS004G022082F04AtanDown)) = q11EdgeS004G022082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34694f6b93de4ab2 : q11EdgeS004G022082F04AtanShifted.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5630007aa55c1db2 : q11EdgeS004G022082F04AtanShifted.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanShifted_exact : atanS q11EdgeS004G022082F04AtanReduced = q11EdgeS004G022082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082F04AtanReduced q11EdgeS004G022082F04AtanRatio q11EdgeS004G022082F04AtanIndex q11EdgeS004G022082F04AtanSeries q11EdgeS004G022082F04AtanShifted
    q11EdgeS004G022082F04AtanIndex_exact q11EdgeS004G022082F04AtanRatio_exact q11EdgeS004G022082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04AtanSeries.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a83fa7d7ed021472
  have hBridge5 : q11EdgeS004G022082F04AtanSeries.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fde01b1158b6fd9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G022082F04AtanSeries.lo) = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G022082F04AtanSeries.hi) = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G022082F04AtanShifted.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34694f6b93de4ab2
  have hBridge17 : q11EdgeS004G022082F04AtanShifted.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5630007aa55c1db2
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G022082F04AtanSeries.lo) = q11EdgeS004G022082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G022082F04AtanSeries.hi) = q11EdgeS004G022082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G022082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_87b9c6480459d2b6 : q11EdgeS004G022082F04AtanPositive.lo = N3.frac (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc71ce1538af820c : q11EdgeS004G022082F04AtanPositive.hi = N3.frac (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G022082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082F04AtanPositive_exact : atanP q11EdgeS004G022082F04AtanMagnitude = q11EdgeS004G022082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082F04AtanMagnitude q11EdgeS004G022082F04AtanReduced q11EdgeS004G022082F04AtanShifted q11EdgeS004G022082F04AtanPositive
    q11EdgeS004G022082F04AtanReduced_exact q11EdgeS004G022082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04AtanMagnitude = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (1 : Int) * 4619745136950000000000 < (38072498003779380003269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33452752866829380003268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082F04AtanShifted.lo = N3.frac (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34694f6b93de4ab2
  have hBridge24 : q11EdgeS004G022082F04AtanShifted.hi = N3.frac (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5630007aa55c1db2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (30910825685659111900634689373531529630440774058573649752601389542769877382980015377417915859736410553419982332130456754719155549769642008692367403973199 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F04AtanShifted.hi) = N3.frac (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (30910825685377605944465837898846720444292431108907519698995203644811524700377206952301073033017739499368417826009350291291009089630415933508592225289649 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F04AtanShifted.lo) = N3.frac (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082F04AtanPositive.lo = N3.frac (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87b9c6480459d2b6
  have hBridge46 : q11EdgeS004G022082F04AtanPositive.hi = N3.frac (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc71ce1538af820c
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082F04AtanShifted.hi) = q11EdgeS004G022082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082F04AtanShifted.lo) = q11EdgeS004G022082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082F04AtanValue_exact : atanI q11EdgeS004G022082F04AtanArgument = q11EdgeS004G022082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082F04AtanArgument q11EdgeS004G022082F04AtanMagnitude q11EdgeS004G022082F04AtanPositive q11EdgeS004G022082F04AtanValue
    q11EdgeS004G022082F04AtanMagnitude_exact q11EdgeS004G022082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04AtanArgument = N3.frac (38072498003779380003269) (4619745136950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4619745136950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4619745136949999999999 rfl
  have hInt7 : (0 : Int) * 4619745136950000000000 ≤ (38072498003779380003269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38072498003779380003269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082F04AtanPositive.lo = N3.frac (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_87b9c6480459d2b6
  have hBridge10 : q11EdgeS004G022082F04AtanPositive.hi = N3.frac (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bc71ce1538af820c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1594342330377 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3656226460578711834590054183177512532189318182798641912653768693529415863231833903837476243187238319664090125784900493076518106527931281012562236205709442032894738432 rfl
  have hInt13 : (7080008393846131723621292418887211995063902347670026730212218989600430666382131565567299390560742915871966495668602912074461862707469435435673730078590804253513587757 : Int) * 1099511627776 < ((1594342330377 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1226383381399894764805225234045861642895598599713289527986881488634642122015955761381940021135504591478076683672174553045893492932955552724307242194290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS004G022082F04AtanPositive.lo) = N3.frac (1594342330377) 1099511627776 := root129_rdn_cert (1594342330377 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1594342330379 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4677224435356728789321823702795033539294745089303600527590642503826376831821387504212445409885313824860970598475911278782434001114304555930852286838469607343075098623 rfl
  have hInt17 : (7080008393851501023651977812203489480616503572134724267698479333590626139827606400514314344998064915003185275486484068635867018580530454495322027293339658283037778899 : Int) * 1099511627776 ≤ (1594342330379 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205385406621877810073455714428340635790171693208330913050007678337681153426402161006970854437429086281196210981163767339977598346582277806017191561530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS004G022082F04AtanPositive.hi) = N3.frac (1594342330379) 1099511627776 := root129_rup_cert (1594342330379 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082F04AtanValue.lo = N3.frac (1594342330377) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G022082F04AtanValue.hi = N3.frac (1594342330379) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1594342330377 : Int) * 1099511627776 = (1594342330377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082F04AtanPositive.lo) = q11EdgeS004G022082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1594342330379 : Int) * 1099511627776 = (1594342330379 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082F04AtanPositive.hi) = q11EdgeS004G022082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082F04 : EV := ⟨⟨((478129339773 : Rat) / 68719476736), ((7650069442899 : Rat) / 1099511627776)⟩, ⟨((2074273719651 : Rat) / 1099511627776), ((259284215081 : Rat) / 137438953472)⟩, ⟨((1594342330377 : Rat) / 1099511627776), ((1594342330379 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G022082F04AtU_exact : edge q11EdgeS004G022082F04U q11EdgeS004G022082Y = q11EdgeS004G022082F04 := by
  refine q11Edge082_exact q11EdgeS004G022082F04U q11EdgeS004G022082Y q11EdgeS004G022082F04LogArgument q11EdgeS004G022082F04AtanArgument q11EdgeS004G022082F04LogValue q11EdgeS004G022082F04AtanValue q11EdgeS004G022082F04
    q11EdgeS004G022082F04LogArgument_exact q11EdgeS004G022082F04AtanArgument_exact q11EdgeS004G022082F04LogValue_exact q11EdgeS004G022082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082F04U = N3.frac (38072498003779380003269) (5813945009834792405000) := rfl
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
  have hInt18 : (0 : Int) * 5813945009834792405000 ≤ (38072498003779380003269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38072498003779380003269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082F04LogValue.lo = N3.frac (2074273719651) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G022082F04LogValue.hi = N3.frac (259284215081) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2074273719651 : Int) * (1099511627776 : Int) = (2074273719651 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) = N3.frac (2074273719651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (259284215081 : Int) * (137438953472 : Int) = (259284215081 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) = N3.frac (259284215081) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082F04AtanValue.lo = N3.frac (1594342330377) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G022082F04AtanValue.hi = N3.frac (1594342330379) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2074273719651 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (974762091875 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) - (1 : Rat)) = N3.frac (974762091875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10228000226501767881696946946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38072498003779380003269 : Int) * (974762091875 : Int) * (10228000226501767881696946946048 : Int) = (59378604475313200172763255645343 : Int) * 5813945009834792405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) - (1 : Rat))) = N3.frac (59378604475313200172763255645343) (10228000226501767881696946946048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (1594342330377 : Int) * (9988281471193132696969674752 : Int) = (11508523792801056265828359375 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.lo) = N3.frac (11508523792801056265828359375) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10228000226501767881696946946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10228000226501767881696946946048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((59378604475313200172763255645343 : Int) * 9988281471193132696969674752 + (11508523792801056265828359375 : Int) * 10228000226501767881696946946048) * (10228000226501767881696946946048 : Int) = (71163332839141481788971495645343 : Int) * 10228000226501767881696946946048 * 9988281471193132696969674752 := rfl
  have hBridge57 : ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.lo)) = N3.frac (71163332839141481788971495645343) (10228000226501767881696946946048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((259284215081 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (121845261609 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) - (1 : Rat)) = N3.frac (121845261609) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (799062517695450615757573980160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38072498003779380003269 : Int) * (121845261609 : Int) * (799062517695450615757573980160000 : Int) = (4638953479378628827218134580199821 : Int) * 5813945009834792405000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) - (1 : Rat))) = N3.frac (4638953479378628827218134580199821) (799062517695450615757573980160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (1594342330379 : Int) * (9988281471193132696969674752 : Int) = (11508523792815492969381328125 : Int) * 1162789001966958481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.hi) = N3.frac (11508523792815492969381328125) (9988281471193132696969674752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (799062517695450615757573980160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9988281471193132696969674752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (799062517695450615757573980160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4638953479378628827218134580199821 : Int) * 9988281471193132696969674752 + (11508523792815492969381328125 : Int) * 799062517695450615757573980160000) * (799062517695450615757573980160000 : Int) = (5559635382803868264768640830199821 : Int) * 799062517695450615757573980160000 * 9988281471193132696969674752 := rfl
  have hBridge77 : ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.hi)) = N3.frac (5559635382803868264768640830199821) (799062517695450615757573980160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10228000226501767881696946946048 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7650069436368 : Int) * 10228000226501767881696946946048 ≤ (71163332839141481788971495645343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3570453067781474936555258773504 rfl
  have hInt80 : (71163332839141481788971495645343 : Int) * 1099511627776 < ((7650069436368 : Int)+1) * 10228000226501767881696946946048 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6657547158720292945141688172543 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.lo))) = N3.frac (7650069436368) 1099511627776 := root129_rdn_cert (7650069436368 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (799062517695450615757573980160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7650069442899 : Int)-1) * 799062517695450615757573980160000 < (5559635382803868264768640830199821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616915827621792625469502150148095 rfl
  have hInt84 : (5559635382803868264768640830199821 : Int) * 1099511627776 ≤ (7650069442899 : Int) * 799062517695450615757573980160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182146690073657990288071830011904 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.hi))) = N3.frac (7650069442899) 1099511627776 := root129_rup_cert (7650069442899 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082F04.g.lo = N3.frac (478129339773) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7650069436368 : Int) * 68719476736 = (478129339773 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.lo))) = q11EdgeS004G022082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082F04.g.hi = N3.frac (7650069442899) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7650069442899 : Int) * 1099511627776 = (7650069442899 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082F04AtanValue.hi))) = q11EdgeS004G022082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082F04.l.lo = N3.frac (2074273719651) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2074273719651 : Int) * 1099511627776 = (2074273719651 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.lo) = q11EdgeS004G022082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082F04.l.hi = N3.frac (259284215081) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (259284215081 : Int) * 137438953472 = (259284215081 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082F04LogValue.hi) = q11EdgeS004G022082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082F04.a.lo = N3.frac (1594342330377) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1594342330377 : Int) * 1099511627776 = (1594342330377 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G022082F04AtanValue.lo = q11EdgeS004G022082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082F04.a.hi = N3.frac (1594342330379) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1594342330379 : Int) * 1099511627776 = (1594342330379 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G022082F04AtanValue.hi = q11EdgeS004G022082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082F04_exact : edge (q11EdgeS004G022082X + frequencyEdge 4) q11EdgeS004G022082Y = q11EdgeS004G022082F04 := by
  rw [q11EdgeS004G022082F04U_exact]
  exact q11EdgeS004G022082F04AtU_exact

end Li2Lean.P0.Q11Data
end
