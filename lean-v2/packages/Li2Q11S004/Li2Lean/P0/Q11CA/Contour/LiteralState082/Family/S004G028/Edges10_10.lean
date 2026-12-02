/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G028.Coordinates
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
def q11EdgeS004G028082F01U : Rat := ((21090179850732855539221 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082F01LogArgument : Rat := ((475064062766974415658738815035066902669286841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082F01AtanArgument : Rat := ((21090179850732855539221 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082F01U_exact : q11EdgeS004G028082X + frequencyEdge 1 = q11EdgeS004G028082F01U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 2 + (3 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (21090179850732855539221 : Int) * 6154378315848907645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G028082X + frequencyEdge 1) = N3.frac (21090179850732855539221) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082F01U = N3.frac (21090179850732855539221) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21090179850732855539221 : Int) * 6154378315848907645000 = (21090179850732855539221 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X + frequencyEdge 1) = q11EdgeS004G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082F01LogArgument_exact : q11EdgeS004G028082F01U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082F01LogArgument := by
  have hBridge1 : q11EdgeS004G028082F01U = N3.frac (21090179850732855539221) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21090179850732855539221 : Int) * (21090179850732855539221 : Int) * (37876372454591236829372080539739446025000000 : Int) = (444795686136258132753016315035066902669286841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082F01U * q11EdgeS004G028082F01U) = N3.frac (444795686136258132753016315035066902669286841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01U ^ 2) = (q11EdgeS004G028082F01U * q11EdgeS004G028082F01U) := pow_two q11EdgeS004G028082F01U
  have hBridge8 : (q11EdgeS004G028082F01U ^ 2) = N3.frac (444795686136258132753016315035066902669286841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt10 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1100334069830000000 : Int) * (1100334069830000000 : Int) * (1515054898183649473174883221589577841 : Int) = (1210735065228651316228900000000000000 : Int) * 1230875663169781529 * 1230875663169781529 := rfl
  have hBridge14 : (q11EdgeS004G028082Y * q11EdgeS004G028082Y) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G028082Y ^ 2) = (q11EdgeS004G028082Y * q11EdgeS004G028082Y) := pow_two q11EdgeS004G028082Y
  have hBridge16 : (q11EdgeS004G028082Y ^ 2) = N3.frac (1210735065228651316228900000000000000) (1515054898183649473174883221589577841) := hBridge15.trans hBridge14
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1515054898183649473174883221589577841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((444795686136258132753016315035066902669286841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082F01U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082F01LogArgument = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 = (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082F01U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082F01AtanArgument_exact : q11EdgeS004G028082F01U / q11EdgeS004G028082Y = q11EdgeS004G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G028082F01U = N3.frac (21090179850732855539221) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21090179850732855539221 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (21090179850732855539221 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082F01U / q11EdgeS004G028082Y) = N3.frac (21090179850732855539221) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082F01AtanArgument = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (21090179850732855539221 : Int) * 5501670349150000000000 = (21090179850732855539221 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082F01U / q11EdgeS004G028082Y) = q11EdgeS004G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082F01LogK : Int := 4
def q11EdgeS004G028082F01LogDown : Rat := ((861913422373 : Rat) / 1099511627776)
def q11EdgeS004G028082F01LogUp : Rat := ((430956711187 : Rat) / 549755813888)
def q11EdgeS004G028082F01LogY : Rat := ((-237598205403 : Rat) / 1961425050149)
theorem q11EdgeS004G028082F01LogK_exact : logRed q11EdgeS004G028082F01LogArgument = q11EdgeS004G028082F01LogK := by
  have hBridge1 : q11EdgeS004G028082F01LogArgument = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12961019823357977001826735409105474191354761 : Int) * 475064062766974415658738815035066902669286841 + (-162563475218476637020658494119510529623207980 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082F01LogArgument.num = (475064062766974415658738815035066902669286841 : Int) ∧ q11EdgeS004G028082F01LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (12961019823357977001826735409105474191354761) (-162563475218476637020658494119510529623207980) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 475064062766974415658738815035066902669286841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (475064062766974415658738815035066902669286841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 475064062766974415658738815035066902669286841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606021959273459789269953288635831136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (475064062766974415658738815035066902669286841 : Int) * 1 * (606021959273459789269953288635831136400000000 : Int) = (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082F01LogArgument / pow2z (4 : Int)) = N3.frac (475064062766974415658738815035066902669286841) (606021959273459789269953288635831136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (606021959273459789269953288635831136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606021959273459789269953288635831136399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (475064062766974415658738815035066902669286841 : Int) * 3 ≤ (4 : Int) * 606021959273459789269953288635831136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998895648792915910103596709438123837592139477 rfl
  have hBridge42 : (q11EdgeS004G028082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (606021959273459789269953288635831136400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606021959273459789269953288635831136399999999 rfl
  have hInt45 : (2 : Int) * 606021959273459789269953288635831136400000000 ≤ (475064062766974415658738815035066902669286841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213148269754003668436309867833538435207860523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 475064062766974415658738815035066902669286841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G028082F01LogDown_exact : rdn (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK) = q11EdgeS004G028082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogArgument = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606021959273459789269953288635831136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (475064062766974415658738815035066902669286841 : Int) * 1 * (606021959273459789269953288635831136400000000 : Int) = (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK) = N3.frac (475064062766974415658738815035066902669286841) (606021959273459789269953288635831136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606021959273459789269953288635831136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (861913422373 : Int) * 606021959273459789269953288635831136400000000 ≤ (475064062766974415658738815035066902669286841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217322777421515652484289425132359271766895616 rfl
  have hInt18 : (475064062766974415658738815035066902669286841 : Int) * 1099511627776 < ((861913422373 : Int)+1) * 606021959273459789269953288635831136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388699181851944136785663863503471864633104383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK)) = N3.frac (861913422373) 1099511627776 := root129_rdn_cert (861913422373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F01LogDown = N3.frac (861913422373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861913422373 : Int) * 1099511627776 = (861913422373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK)) = q11EdgeS004G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F01LogUp_exact : rup (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK) = q11EdgeS004G028082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G028082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogArgument = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606021959273459789269953288635831136400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (475064062766974415658738815035066902669286841 : Int) * 1 * (606021959273459789269953288635831136400000000 : Int) = (475064062766974415658738815035066902669286841 : Int) * 37876372454591236829372080539739446025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK) = N3.frac (475064062766974415658738815035066902669286841) (606021959273459789269953288635831136400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606021959273459789269953288635831136400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((861913422374 : Int)-1) * 606021959273459789269953288635831136400000000 < (475064062766974415658738815035066902669286841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217322777421515652484289425132359271766895615 rfl
  have hInt18 : (475064062766974415658738815035066902669286841 : Int) * 1099511627776 ≤ (861913422374 : Int) * 606021959273459789269953288635831136400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388699181851944136785663863503471864633104384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK)) = N3.frac (861913422374) 1099511627776 := root129_rup_cert (861913422374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082F01LogUp = N3.frac (430956711187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (861913422374 : Int) * 549755813888 = (430956711187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082F01LogArgument / pow2z q11EdgeS004G028082F01LogK)) = q11EdgeS004G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082F01LogY_exact : logCoordinate q11EdgeS004G028082F01LogDown = q11EdgeS004G028082F01LogY := by
  have hBridge1 : q11EdgeS004G028082F01LogDown = N3.frac (861913422373) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((861913422373 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-237598205403 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082F01LogDown - (1 : Rat)) = N3.frac (-237598205403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((861913422373 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1961425050149 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082F01LogDown + (1 : Rat)) = N3.frac (1961425050149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-237598205403 : Int) * 1099511627776 * (1961425050149 : Int) = (-237598205403 : Int) * 1099511627776 * (1961425050149 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082F01LogDown - (1 : Rat)) / (q11EdgeS004G028082F01LogDown + (1 : Rat))) = N3.frac (-237598205403) (1961425050149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082F01LogDown = ((q11EdgeS004G028082F01LogDown - (1 : Rat)) / (q11EdgeS004G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082F01LogDown = N3.frac (-237598205403) (1961425050149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt23 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-237598205403 : Int) * 1961425050149 = (-237598205403 : Int) * 1961425050149 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082F01LogDown = q11EdgeS004G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082F01LogH0 : Rat := ((326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852 : Rat) / 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385)
def q11EdgeS004G028082F01LogH1 : Rat := ((85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089 : Rat) / 253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155)
def q11EdgeS004G028082F01LogH2 : Rat := ((4430995763565250118231790616892302404914427317192800208912309772343620390752 : Rat) / 21922548260151372410930789515385509961979268675488771162793737853079995341385)
def q11EdgeS004G028082F01LogH3 : Rat := ((164689876329852401581698692556018616038941277498055 : Rat) / 1139666008764042696131625211351710110289271466698877)
def q11EdgeS004G028082F01LogH4 : Rat := ((42827146665768614419675892 : Rat) / 380871634507848709327297899)
def q11EdgeS004G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F01LogP1 : Rat := ((56452907210726178392409 : Rat) / 3847188227352007164922201)
def q11EdgeS004G028082F01LogP2 : Rat := ((3186930732542859746909671825795381719588823281 : Rat) / 14800857256675879170540587160411819614146382684401)
def q11EdgeS004G028082F01LogP3 : Rat := ((179911504931253668876412598464880390754667930230288273724680572873929 : Rat) / 56941683792600967301118933806196129771374723832438366656607111306701286601)
def q11EdgeS004G028082F01LogP4 : Rat := ((10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961 : Rat) / 219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801)
def q11EdgeS004G028082F01LogP5 : Rat := ((573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049 : Rat) / 842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001)
def q11EdgeS004G028082F01LogP6 : Rat := ((32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041 : Rat) / 3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201)
theorem q11EdgeS004G028082F01LogH6_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 6 0 = q11EdgeS004G028082F01LogH6 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082F01LogH5_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 5 1 = q11EdgeS004G028082F01LogH5 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3847188227352007164922201 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH6)) = q11EdgeS004G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 5 0 q11EdgeS004G028082F01LogH6 q11EdgeS004G028082F01LogH5 q11EdgeS004G028082F01LogH6_exact hBridge32
theorem q11EdgeS004G028082F01LogH4_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 4 2 = q11EdgeS004G028082F01LogH4 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH4 = N3.frac (42827146665768614419675892) (380871634507848709327297899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42319070500872078814144211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (1 : Int) * (42319070500872078814144211 : Int) = (56452907210726178392409 : Int) * 3847188227352007164922201 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH5) = N3.frac (56452907210726178392409) (42319070500872078814144211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42319070500872078814144211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (380871634507848709327297899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42319070500872078814144211 + (56452907210726178392409 : Int) * 9) * (380871634507848709327297899 : Int) = (42827146665768614419675892 : Int) * 9 * 42319070500872078814144211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH5)) = N3.frac (42827146665768614419675892) (380871634507848709327297899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (380871634507848709327297899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380871634507848709327297899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42827146665768614419675892 : Int) * 380871634507848709327297899 = (42827146665768614419675892 : Int) * 380871634507848709327297899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH5)) = q11EdgeS004G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 4 1 q11EdgeS004G028082F01LogH5 q11EdgeS004G028082F01LogH4 q11EdgeS004G028082F01LogH5_exact hBridge32
theorem q11EdgeS004G028082F01LogH3_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 3 3 = q11EdgeS004G028082F01LogH3 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH3 = N3.frac (164689876329852401581698692556018616038941277498055) (1139666008764042696131625211351710110289271466698877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH4 = N3.frac (42827146665768614419675892) (380871634507848709327297899) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (380871634507848709327297899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (162809429823434670875946458764530015755610209528411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (42827146665768614419675892 : Int) * (162809429823434670875946458764530015755610209528411 : Int) = (268635215202532957964604827355514326190152567092 : Int) * 3847188227352007164922201 * 380871634507848709327297899 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH4) = N3.frac (268635215202532957964604827355514326190152567092) (162809429823434670875946458764530015755610209528411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162809429823434670875946458764530015755610209528411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1139666008764042696131625211351710110289271466698877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 162809429823434670875946458764530015755610209528411 + (268635215202532957964604827355514326190152567092 : Int) * 7) * (1139666008764042696131625211351710110289271466698877 : Int) = (164689876329852401581698692556018616038941277498055 : Int) * 7 * 162809429823434670875946458764530015755610209528411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH4)) = N3.frac (164689876329852401581698692556018616038941277498055) (1139666008764042696131625211351710110289271466698877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1139666008764042696131625211351710110289271466698877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1139666008764042696131625211351710110289271466698877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164689876329852401581698692556018616038941277498055 : Int) * 1139666008764042696131625211351710110289271466698877 = (164689876329852401581698692556018616038941277498055 : Int) * 1139666008764042696131625211351710110289271466698877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH4)) = q11EdgeS004G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 3 2 q11EdgeS004G028082F01LogH4 q11EdgeS004G028082F01LogH3 q11EdgeS004G028082F01LogH4_exact hBridge32
theorem q11EdgeS004G028082F01LogH2_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 2 4 = q11EdgeS004G028082F01LogH2 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH2 = N3.frac (4430995763565250118231790616892302404914427317192800208912309772343620390752) (21922548260151372410930789515385509961979268675488771162793737853079995341385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH3 = N3.frac (164689876329852401581698692556018616038941277498055) (1139666008764042696131625211351710110289271466698877) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1139666008764042696131625211351710110289271466698877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4384509652030274482186157903077101992395853735097754232558747570615999068277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (164689876329852401581698692556018616038941277498055 : Int) * (4384509652030274482186157903077101992395853735097754232558747570615999068277 : Int) = (9297222306995127209126542763040082503714716419009195270712440345524264495 : Int) * 3847188227352007164922201 * 1139666008764042696131625211351710110289271466698877 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH3) = N3.frac (9297222306995127209126542763040082503714716419009195270712440345524264495) (4384509652030274482186157903077101992395853735097754232558747570615999068277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4384509652030274482186157903077101992395853735097754232558747570615999068277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21922548260151372410930789515385509961979268675488771162793737853079995341385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4384509652030274482186157903077101992395853735097754232558747570615999068277 + (9297222306995127209126542763040082503714716419009195270712440345524264495 : Int) * 5) * (21922548260151372410930789515385509961979268675488771162793737853079995341385 : Int) = (4430995763565250118231790616892302404914427317192800208912309772343620390752 : Int) * 5 * 4384509652030274482186157903077101992395853735097754232558747570615999068277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH3)) = N3.frac (4430995763565250118231790616892302404914427317192800208912309772343620390752) (21922548260151372410930789515385509961979268675488771162793737853079995341385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21922548260151372410930789515385509961979268675488771162793737853079995341385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21922548260151372410930789515385509961979268675488771162793737853079995341385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4430995763565250118231790616892302404914427317192800208912309772343620390752 : Int) * 21922548260151372410930789515385509961979268675488771162793737853079995341385 = (4430995763565250118231790616892302404914427317192800208912309772343620390752 : Int) * 21922548260151372410930789515385509961979268675488771162793737853079995341385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH3)) = q11EdgeS004G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 2 3 q11EdgeS004G028082F01LogH3 q11EdgeS004G028082F01LogH2 q11EdgeS004G028082F01LogH3_exact hBridge32
theorem q11EdgeS004G028082F01LogH1_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 1 5 = q11EdgeS004G028082F01LogH1 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH1 = N3.frac (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089) (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH2 = N3.frac (4430995763565250118231790616892302404914427317192800208912309772343620390752) (21922548260151372410930789515385509961979268675488771162793737853079995341385) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21922548260151372410930789515385509961979268675488771162793737853079995341385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (4430995763565250118231790616892302404914427317192800208912309772343620390752 : Int) * (84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385 : Int) = (250142592691669857085337707752803365119706355887661831284205180987307686619518109145623239770601568 : Int) * 3847188227352007164922201 * 21922548260151372410930789515385509961979268675488771162793737853079995341385 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH2) = N3.frac (250142592691669857085337707752803365119706355887661831284205180987307686619518109145623239770601568) (84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385 + (250142592691669857085337707752803365119706355887661831284205180987307686619518109145623239770601568 : Int) * 3) * (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 : Int) = (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089 : Int) * 3 * 84340169580010587238151554276545614898442432816698386753897250900358040000312903541497370465960588385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH2)) = N3.frac (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089) (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089 : Int) * 253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 = (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089 : Int) * 253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH2)) = q11EdgeS004G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 1 4 q11EdgeS004G028082F01LogH2 q11EdgeS004G028082F01LogH1 q11EdgeS004G028082F01LogH2_exact hBridge32
theorem q11EdgeS004G028082F01LogH0_exact : hsum (q11EdgeS004G028082F01LogY ^ 2) 0 6 = q11EdgeS004G028082F01LogH0 := by
  have hBridge1 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt2 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge6 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge8 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082F01LogH0 = N3.frac (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852) (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082F01LogH1 = N3.frac (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089) (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155) := rfl
  have hInt19 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56452907210726178392409 : Int) * (85090597358085596809407567399804024993801551884361372247749866443319963060171457868934240185272393089 : Int) * (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) = (1601203865720422764372524519567276840673889612244499888249149095860374274619280501019073858727401385062613088140379447220467 : Int) * 3847188227352007164922201 * 253020508740031761714454662829636844695327298450095160261691752701074120000938710624492111397881765155 := rfl
  have hBridge23 : ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH1) = N3.frac (1601203865720422764372524519567276840673889612244499888249149095860374274619280501019073858727401385062613088140379447220467) (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 + (1601203865720422764372524519567276840673889612244499888249149095860374274619280501019073858727401385062613088140379447220467 : Int) * 1) * (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) = (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852 : Int) * 1 * 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH1)) = N3.frac (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852) (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852 : Int) * 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 = (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852 : Int) * 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082F01LogY ^ 2) * q11EdgeS004G028082F01LogH1)) = q11EdgeS004G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 0 5 q11EdgeS004G028082F01LogH1 q11EdgeS004G028082F01LogH0 q11EdgeS004G028082F01LogH1_exact hBridge32
theorem q11EdgeS004G028082F01LogP0_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F01LogP0 := by
  have hBridge1 : q11EdgeS004G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082F01LogP1_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F01LogP1 := by
  have hBridge1 : q11EdgeS004G028082F01LogP1 = N3.frac (56452907210726178392409) (3847188227352007164922201) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56452907210726178392409 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP0 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56452907210726178392409 : Int) * 3847188227352007164922201 = (56452907210726178392409 : Int) * 3847188227352007164922201 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP0 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 0 q11EdgeS004G028082F01LogP0 q11EdgeS004G028082F01LogP1 q11EdgeS004G028082F01LogP0_exact hBridge19
theorem q11EdgeS004G028082F01LogP2_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F01LogP2 := by
  have hBridge1 : q11EdgeS004G028082F01LogP2 = N3.frac (3186930732542859746909671825795381719588823281) (14800857256675879170540587160411819614146382684401) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP1 = N3.frac (56452907210726178392409) (3847188227352007164922201) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14800857256675879170540587160411819614146382684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56452907210726178392409 : Int) * (56452907210726178392409 : Int) * (14800857256675879170540587160411819614146382684401 : Int) = (3186930732542859746909671825795381719588823281 : Int) * 3847188227352007164922201 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP1 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (3186930732542859746909671825795381719588823281) (14800857256675879170540587160411819614146382684401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14800857256675879170540587160411819614146382684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14800857256675879170540587160411819614146382684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3186930732542859746909671825795381719588823281 : Int) * 14800857256675879170540587160411819614146382684401 = (3186930732542859746909671825795381719588823281 : Int) * 14800857256675879170540587160411819614146382684401 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP1 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 1 q11EdgeS004G028082F01LogP1 q11EdgeS004G028082F01LogP2 q11EdgeS004G028082F01LogP1_exact hBridge19
theorem q11EdgeS004G028082F01LogP3_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F01LogP3 := by
  have hBridge1 : q11EdgeS004G028082F01LogP3 = N3.frac (179911504931253668876412598464880390754667930230288273724680572873929) (56941683792600967301118933806196129771374723832438366656607111306701286601) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP2 = N3.frac (3186930732542859746909671825795381719588823281) (14800857256675879170540587160411819614146382684401) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (14800857256675879170540587160411819614146382684401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56941683792600967301118933806196129771374723832438366656607111306701286601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3186930732542859746909671825795381719588823281 : Int) * (56452907210726178392409 : Int) * (56941683792600967301118933806196129771374723832438366656607111306701286601 : Int) = (179911504931253668876412598464880390754667930230288273724680572873929 : Int) * 14800857256675879170540587160411819614146382684401 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP2 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (179911504931253668876412598464880390754667930230288273724680572873929) (56941683792600967301118933806196129771374723832438366656607111306701286601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56941683792600967301118933806196129771374723832438366656607111306701286601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56941683792600967301118933806196129771374723832438366656607111306701286601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179911504931253668876412598464880390754667930230288273724680572873929 : Int) * 56941683792600967301118933806196129771374723832438366656607111306701286601 = (179911504931253668876412598464880390754667930230288273724680572873929 : Int) * 56941683792600967301118933806196129771374723832438366656607111306701286601 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP2 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 2 q11EdgeS004G028082F01LogP2 q11EdgeS004G028082F01LogP3 q11EdgeS004G028082F01LogP2_exact hBridge19
theorem q11EdgeS004G028082F01LogP4_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F01LogP4 := by
  have hBridge1 : q11EdgeS004G028082F01LogP4 = N3.frac (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961) (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP3 = N3.frac (179911504931253668876412598464880390754667930230288273724680572873929) (56941683792600967301118933806196129771374723832438366656607111306701286601) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (56941683792600967301118933806196129771374723832438366656607111306701286601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (179911504931253668876412598464880390754667930230288273724680572873929 : Int) * (56452907210726178392409 : Int) * (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 : Int) = (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961 : Int) * 56941683792600967301118933806196129771374723832438366656607111306701286601 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP3 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961) (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961 : Int) * 219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 = (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961 : Int) * 219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP3 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 3 q11EdgeS004G028082F01LogP3 q11EdgeS004G028082F01LogP4 q11EdgeS004G028082F01LogP3_exact hBridge19
theorem q11EdgeS004G028082F01LogP5_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F01LogP5 := by
  have hBridge1 : q11EdgeS004G028082F01LogP5 = N3.frac (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049) (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP4 = N3.frac (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961) (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10156527494026168645479047044138537641074031803055910352017731579115589158204712934247604961 : Int) * (56452907210726178392409 : Int) * (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 : Int) = (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049 : Int) * 219065375532495031787406634484534064671279046277138666893239612728202701299514035172720442768728801 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP4 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049) (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049 : Int) * 842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 = (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049 : Int) * 842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP4 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 4 q11EdgeS004G028082F01LogP4 q11EdgeS004G028082F01LogP5 q11EdgeS004G028082F01LogP4_exact hBridge19
theorem q11EdgeS004G028082F01LogP6_exact : (q11EdgeS004G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F01LogP6 := by
  have hBridge1 : q11EdgeS004G028082F01LogP6 = N3.frac (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041) (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201) := rfl
  have hBridge2 : q11EdgeS004G028082F01LogP5 = N3.frac (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049) (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001) := rfl
  have hBridge3 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hInt4 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge8 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge10 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge9.trans hBridge8
  have hInt11 : (842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (573365504203448578663109761279929135264850408648983577007434717783473386220197700994662882039187923900537473141049 : Int) * (56452907210726178392409 : Int) * (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 : Int) = (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041 : Int) * 842785733769061324002312445415608978312864995563797386824704651901634305905613396736896308422539442937188325166894833011001 * 3847188227352007164922201 := rfl
  have hBridge15 : (q11EdgeS004G028082F01LogP5 * (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041) (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041 : Int) * 3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 = (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041 : Int) * 3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 := rfl
  have hBridge19 : (q11EdgeS004G028082F01LogP5 * (q11EdgeS004G028082F01LogY ^ 2)) = q11EdgeS004G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01LogY ^ 2) 5 q11EdgeS004G028082F01LogP5 q11EdgeS004G028082F01LogP6 q11EdgeS004G028082F01LogP5_exact hBridge19
def q11EdgeS004G028082F01LogPositive : QI := ⟨((2780799227739 : Rat) / 1099511627776), ((2780799227747 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082F01LogPositive_exact : logPos q11EdgeS004G028082F01LogArgument q11EdgeS004G028082F01LogK = q11EdgeS004G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082F01LogArgument q11EdgeS004G028082F01LogK q11EdgeS004G028082F01LogDown q11EdgeS004G028082F01LogUp q11EdgeS004G028082F01LogY q11EdgeS004G028082F01LogH0 q11EdgeS004G028082F01LogP6 q11EdgeS004G028082F01LogPositive
    q11EdgeS004G028082F01LogDown_exact q11EdgeS004G028082F01LogUp_exact q11EdgeS004G028082F01LogY_exact q11EdgeS004G028082F01LogH0_exact q11EdgeS004G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01LogDown = N3.frac (861913422373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F01LogUp = N3.frac (430956711187) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082F01LogY = N3.frac (-237598205403) (1961425050149) := rfl
  have hBridge7 : q11EdgeS004G028082F01LogH0 = N3.frac (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852) (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385) := rfl
  have hBridge8 : q11EdgeS004G028082F01LogP6 = N3.frac (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041) (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (861913422373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 861913422372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1961425050149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1961425050148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-237598205403 : Int) * 1 < (0 : Int) * 1961425050149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237598205402 rfl
  have hBridge16 : q11EdgeS004G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082F01LogY) = N3.frac (237598205403) (1961425050149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-237598205403) (1961425050149))
  have hInt18 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-237598205403 : Int) * (326073711366809032505262816004576733491126912904306493815760440077989582048280438244724152601405086915880118277394890156455852 : Int) * (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) = (-77474528649849628381861138235553618512099561530178705600903798280291842054801457029016825990863762627448352124996405643136220329997368356 : Int) * 1961425050149 * 324472507501088609740890291485009456650453023292061993927511290982129207773661157743705078742677685530817505189254510709235385 := rfl
  have hBridge22 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0) = N3.frac (-77474528649849628381861138235553618512099561530178705600903798280291842054801457029016825990863762627448352124996405643136220329997368356) (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77474528649849628381861138235553618512099561530178705600903798280291842054801457029016825990863762627448352124996405643136220329997368356 : Int) * (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) = (-154949057299699256763722276471107237024199123060357411201807596560583684109602914058033651981727525254896704249992811286272440659994736712 : Int) * 1 * 636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) = N3.frac (-154949057299699256763722276471107237024199123060357411201807596560583684109602914058033651981727525254896704249992811286272440659994736712) (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6359637011126747327762527073196957597130535619013256604239635677289455849840240246155366474910939291353781251808422081728111462955928917248616649132480662896949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237598205403 : Int) * (32368149606628513213380157224508563333321113587675721913811187206686061342194330749460647124383913403677703526677444970119919978527897041 : Int) * (6359637011126747327762527073196957597130535619013256604239635677289455849840240246155366474910939291353781251808422081728111462955928917248616649132480662896949 : Int) = (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 1961425050149 * 3242355353136555679323653114850212238809662390837017661217755960528805427320023386814950176289178990085139160573959400999080496196918624708742133201 := rfl
  have hBridge32 : ((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) = N3.frac (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523) (6359637011126747327762527073196957597130535619013256604239635677289455849840240246155366474910939291353781251808422081728111462955928917248616649132480662896949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1961425050149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-237598205403 : Int) * (-237598205403 : Int) * (3847188227352007164922201 : Int) = (56452907210726178392409 : Int) * 1961425050149 * 1961425050149 := rfl
  have hBridge37 : (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) = N3.frac (56452907210726178392409) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082F01LogY ^ 2) = (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogY) := pow_two q11EdgeS004G028082F01LogY
  have hBridge39 : (q11EdgeS004G028082F01LogY ^ 2) = N3.frac (56452907210726178392409) (3847188227352007164922201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3847188227352007164922201 - (56452907210726178392409 : Int) * 1) * (3847188227352007164922201 : Int) = (3790735320141280986529792 : Int) * 1 * 3847188227352007164922201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2)) = N3.frac (3790735320141280986529792) (3847188227352007164922201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6359637011126747327762527073196957597130535619013256604239635677289455849840240246155366474910939291353781251808422081728111462955928917248616649132480662896949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3847188227352007164922201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6266316909050496902892887108598589324439961767242135058819037456871276225037836401706615014439800840190458264291460177029001191932050885564835986391520675627008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3790735320141280986529792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 3847188227352007164922201 * (6266316909050496902892887108598589324439961767242135058819037456871276225037836401706615014439800840190458264291460177029001191932050885564835986391520675627008 : Int) = (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 6359637011126747327762527073196957597130535619013256604239635677289455849840240246155366474910939291353781251808422081728111462955928917248616649132480662896949 * (3790735320141280986529792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))) = N3.frac (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523) (6266316909050496902892887108598589324439961767242135058819037456871276225037836401706615014439800840190458264291460177029001191932050885564835986391520675627008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6266316909050496902892887108598589324439961767242135058819037456871276225037836401706615014439800840190458264291460177029001191932050885564835986391520675627008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * (3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 : Int) = (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 1 * 6266316909050496902892887108598589324439961767242135058819037456871276225037836401706615014439800840190458264291460177029001191932050885564835986391520675627008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2)))) = N3.frac (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523) (3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G028082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((430956711187 : Int) * 1099511627776 - (861913422373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (861913422373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (861913422373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (861913422373 : Int) = (1 : Int) * 1099511627776 * (861913422373 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) / q11EdgeS004G028082F01LogDown) = N3.frac (1) (861913422373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-154949057299699256763722276471107237024199123060357411201807596560583684109602914058033651981727525254896704249992811286272440659994736712 : Int) * 3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 - (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365) * (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) = (-293685432167243463324195894503023483185504936582701469630780508362437490702286009696949441017293464469127009610534130372084586129100470861834306872635409048383307 : Int) * 636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 * 3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) = N3.frac (-293685432167243463324195894503023483185504936582701469630780508362437490702286009696949441017293464469127009610534130372084586129100470861834306872635409048383307) (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-293685432167243463324195894503023483185504936582701469630780508362437490702286009696949441017293464469127009610534130372084586129100470861834306872635409048383307 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) * (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Int) = (290946396760504071692475950723416600764483091896954516217362354743478646647580466810406384994730775035654929212504922086110414572440547687485242415255960138170600724558789394597 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogK : Rat) * L2.lo)) = N3.frac (290946396760504071692475950723416600764483091896954516217362354743478646647580466810406384994730775035654929212504922086110414572440547687485242415255960138170600724558789394597) (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-154949057299699256763722276471107237024199123060357411201807596560583684109602914058033651981727525254896704249992811286272440659994736712 : Int) * 3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 + (7690614258750755132789198164153220016602864300361270424634018720493480617719746468152469766924670346715979858142845060137781944600194630713153912523 : Int) * 636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365) * (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) = (-293685432161321690344957813050775800599106957169917264119502330135469296287506029621305236236816062748595013443562825881314595432794378764492157006986280535740597 : Int) * 636428504297294505033118429871891901192354062774201361512885767385386512820250976968780133761922573208826976800800596403786472581070322365 * 3133158454525248451446443554299294662219980883621067529409518728435638112518918200853307507219900420095229132145730088514500595966025442782417993195760337813504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) = N3.frac (-293685432161321690344957813050775800599106957169917264119502330135469296287506029621305236236816062748595013443562825881314595432794378764492157006986280535740597) (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (861913422373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-293685432161321690344957813050775800599106957169917264119502330135469296287506029621305236236816062748595013443562825881314595432794378764492157006986280535740597 : Int) * 861913422373 + (1 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) * (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) = (-293685432159922169263511886466252152059871298835059830977809952084798439351311931188853415348448467286183768437730594127647016927490541012017073362450548119720117 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 * 861913422373 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) / q11EdgeS004G028082F01LogDown)) = N3.frac (-293685432159922169263511886466252152059871298835059830977809952084798439351311931188853415348448467286183768437730594127647016927490541012017073362450548119720117) (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-293685432159922169263511886466252152059871298835059830977809952084798439351311931188853415348448467286183768437730594127647016927490541012017073362450548119720117 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040) * (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Int) = (290946396761202284703789300643378550469689119959895357170501595660533347055206116963555694950530271801960598494838504286292778279517035627904397958389938038727938839251617660763 : Int) * 1206266004992220653806880768405228444954692640194110998822664710447720673319783507328523390279661661736663215876106084078082729446919795471230927380367730058199040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) / q11EdgeS004G028082F01LogDown)) + ((q11EdgeS004G028082F01LogK : Rat) * L2.hi)) = N3.frac (290946396761202284703789300643378550469689119959895357170501595660533347055206116963555694950530271801960598494838504286292778279517035627904397958389938038727938839251617660763) (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2780799227739 : Int) * 115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 ≤ (290946396760504071692475950723416600764483091896954516217362354743478646647580466810406384994730775035654929212504922086110414572440547687485242415255960138170600724558789394597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41419892440147029463358866879707512801914901294281213347692324722666108846556829646484827790479419820587215754245996302228633846290323285836321087915111591399546661313049526272 rfl
  have hInt115 : (290946396760504071692475950723416600764483091896954516217362354743478646647580466810406384994730775035654929212504922086110414572440547687485242415255960138170600724558789394597 : Int) * 1099511627776 < ((2780799227739 : Int)+1) * 115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73618598331358388723485078471438083221138519744738466563221591907861451704112221269092430346237581306337605706106527890398579579052217023233400837855431512600453338686950473727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogK : Rat) * L2.lo))) = N3.frac (2780799227739) 1099511627776 := root129_rdn_cert (2780799227739 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2780799227747 : Int)-1) * 115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 < (290946396761202284703789300643378550469689119959895357170501595660533347055206116963555694950530271801960598494838504286292778279517035627904397958389938038727938839251617660763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3843781643133176252293885775411597572161171997593571863131553129462508131374955509711321835855114527832150283388530568773045376391956084921689503331197970918135826715496153087 rfl
  have hInt119 : (290946396761202284703789300643378550469689119959895357170501595660533347055206116963555694950530271801960598494838504286292778279517035627904397958389938038727938839251617660763 : Int) * 1099511627776 ≤ (2780799227747 : Int) * 115038490771505418186843945351145596023053421039019679910913916630527560550669050915577258136717001126924821460352524192627213425342540309069721925770543104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111194709128372241934550059575733998450892249041426108047782363501065052419294095405865936300861886599092671176963993623854168048950584224148032422439345133081864173284503846912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) / q11EdgeS004G028082F01LogDown)) + ((q11EdgeS004G028082F01LogK : Rat) * L2.hi))) = N3.frac (2780799227747) 1099511627776 := root129_rup_cert (2780799227747 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082F01LogPositive.lo = N3.frac (2780799227739) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G028082F01LogPositive.hi = N3.frac (2780799227747) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2780799227739 : Int) * 1099511627776 = (2780799227739 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogK : Rat) * L2.lo))) = q11EdgeS004G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2780799227747 : Int) * 1099511627776 = (2780799227747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082F01LogY * q11EdgeS004G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082F01LogY) * q11EdgeS004G028082F01LogP6) / ((1 : Rat) - (q11EdgeS004G028082F01LogY ^ 2))))) + ((q11EdgeS004G028082F01LogUp - q11EdgeS004G028082F01LogDown) / q11EdgeS004G028082F01LogDown)) + ((q11EdgeS004G028082F01LogK : Rat) * L2.hi))) = q11EdgeS004G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082F01LogValue : QI := ⟨((2780799227739 : Rat) / 1099511627776), ((2780799227747 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082F01LogValue_exact : logI q11EdgeS004G028082F01LogArgument = q11EdgeS004G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082F01LogArgument q11EdgeS004G028082F01LogK q11EdgeS004G028082F01LogPositive q11EdgeS004G028082F01LogValue q11EdgeS004G028082F01LogK_exact q11EdgeS004G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01LogArgument = N3.frac (475064062766974415658738815035066902669286841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (475064062766974415658738815035066902669286841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475064062766974415658738815035066902669286840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F01LogPositive.lo = N3.frac (2780799227739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G028082F01LogPositive.hi = N3.frac (2780799227747) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082F01LogValue.lo = N3.frac (2780799227739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G028082F01LogValue.hi = N3.frac (2780799227747) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2780799227739 : Int) * 1099511627776 = (2780799227739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G028082F01LogPositive.lo = q11EdgeS004G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2780799227747 : Int) * 1099511627776 = (2780799227747 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082F01LogPositive.hi = q11EdgeS004G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082F01AtanMagnitude : Rat := ((21090179850732855539221 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082F01AtanReduced : Rat := ((5501670349150000000000 : Rat) / 21090179850732855539221)
def q11EdgeS004G028082F01AtanRatio : Rat := ((916501545867144460779 : Rat) / 89862389752081422156884)
def q11EdgeS004G028082F01AtanDown : Rat := ((11213858315 : Rat) / 1099511627776)
def q11EdgeS004G028082F01AtanUp : Rat := ((2803464579 : Rat) / 274877906944)
def q11EdgeS004G028082F01AtanIndex : Nat := 1
theorem q11EdgeS004G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082F01AtanArgument = q11EdgeS004G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082F01AtanArgument = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (21090179850732855539221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21090179850732855539221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082F01AtanMagnitude = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21090179850732855539221 : Int) * 5501670349150000000000 = (21090179850732855539221 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082F01AtanArgument = q11EdgeS004G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082F01AtanMagnitude = q11EdgeS004G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G028082F01AtanMagnitude = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (21090179850732855539221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15588509501582855539220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (21090179850732855539221 : Int) = (5501670349150000000000 : Int) * 1 * (21090179850732855539221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082F01AtanMagnitude) = N3.frac (5501670349150000000000) (21090179850732855539221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082F01AtanReduced = N3.frac (5501670349150000000000) (21090179850732855539221) := rfl
  have hInt14 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 21090179850732855539221 = (5501670349150000000000 : Int) * 21090179850732855539221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082F01AtanMagnitude) = q11EdgeS004G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082F01AtanIndex_exact : atIdx q11EdgeS004G028082F01AtanReduced = q11EdgeS004G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G028082F01AtanReduced = N3.frac (5501670349150000000000) (21090179850732855539221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (21090179850732855539221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21090179850732855539220 rfl
  have hInt12 : (1 : Int) * 21090179850732855539221 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22923182942467144460779 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (21090179850732855539221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21090179850732855539220 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5501670349150000000000 : Int) * 8 < (3 : Int) * 21090179850732855539221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19257176758998566617662 rfl
  have hBridge25 : q11EdgeS004G028082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G028082F01AtanIndex]
theorem q11EdgeS004G028082F01AtanRatio_exact : (q11EdgeS004G028082F01AtanReduced - (q11EdgeS004G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082F01AtanReduced * ((q11EdgeS004G028082F01AtanIndex : Rat) / 4)) = q11EdgeS004G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G028082F01AtanReduced = N3.frac (5501670349150000000000) (21090179850732855539221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G028082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G028082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G028082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84360719402931422156884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 4 - (1 : Int) * 21090179850732855539221) * (84360719402931422156884 : Int) = (916501545867144460779 : Int) * 21090179850732855539221 * 4 := rfl
  have hBridge16 : (q11EdgeS004G028082F01AtanReduced - ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (916501545867144460779) (84360719402931422156884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (21090179850732855539221 : Int) = (1375417587287500000000 : Int) * 21090179850732855539221 * 4 := rfl
  have hBridge22 : (q11EdgeS004G028082F01AtanReduced * ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1375417587287500000000) (21090179850732855539221) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 21090179850732855539221 + (1375417587287500000000 : Int) * 1) * (21090179850732855539221 : Int) = (22465597438020355539221 : Int) * 1 * 21090179850732855539221 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082F01AtanReduced * ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22465597438020355539221) (21090179850732855539221) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (84360719402931422156884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (21090179850732855539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89862389752081422156884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22465597438020355539221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (916501545867144460779 : Int) * 21090179850732855539221 * (89862389752081422156884 : Int) = (916501545867144460779 : Int) * 84360719402931422156884 * (22465597438020355539221 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F01AtanReduced - ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F01AtanReduced * ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (916501545867144460779) (89862389752081422156884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082F01AtanRatio = N3.frac (916501545867144460779) (89862389752081422156884) := rfl
  have hInt35 : (89862389752081422156884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89862389752081422156884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (916501545867144460779 : Int) * 89862389752081422156884 = (916501545867144460779 : Int) * 89862389752081422156884 := rfl
  have hBridge38 : ((q11EdgeS004G028082F01AtanReduced - ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082F01AtanReduced * ((q11EdgeS004G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082F01AtanDown_exact : rdn q11EdgeS004G028082F01AtanRatio = q11EdgeS004G028082F01AtanDown := by
  have hBridge1 : q11EdgeS004G028082F01AtanRatio = N3.frac (916501545867144460779) (89862389752081422156884) := rfl
  have hInt2 : 0 < (89862389752081422156884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11213858315 : Int) * 89862389752081422156884 ≤ (916501545867144460779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28455287097061201107044 rfl
  have hInt4 : (916501545867144460779 : Int) * 1099511627776 < ((11213858315 : Int)+1) * 89862389752081422156884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61407102655020221049839 rfl
  have hBridge5 : (rdn q11EdgeS004G028082F01AtanRatio) = N3.frac (11213858315) 1099511627776 := root129_rdn_cert (11213858315 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11213858315 : Int) * 1099511627776 = (11213858315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082F01AtanRatio) = q11EdgeS004G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082F01AtanUp_exact : rup q11EdgeS004G028082F01AtanRatio = q11EdgeS004G028082F01AtanUp := by
  have hBridge1 : q11EdgeS004G028082F01AtanRatio = N3.frac (916501545867144460779) (89862389752081422156884) := rfl
  have hInt2 : 0 < (89862389752081422156884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11213858316 : Int)-1) * 89862389752081422156884 < (916501545867144460779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28455287097061201107043 rfl
  have hInt4 : (916501545867144460779 : Int) * 1099511627776 ≤ (11213858316 : Int) * 89862389752081422156884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61407102655020221049840 rfl
  have hBridge5 : (rup q11EdgeS004G028082F01AtanRatio) = N3.frac (11213858316) 1099511627776 := root129_rup_cert (11213858316 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082F01AtanUp = N3.frac (2803464579) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11213858316 : Int) * 274877906944 = (2803464579 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082F01AtanRatio) = q11EdgeS004G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082F01AtanH0 : Rat := ((162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS004G028082F01AtanH1 : Rat := ((44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861 : Rat) / (63 * 2 ^ 320))
def q11EdgeS004G028082F01AtanH2 : Rat := ((111303095437021610507636952943889792448372105408515309720466770659981368263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G028082F01AtanH3 : Rat := ((13152450664359595586766434327771572747732846669709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G028082F01AtanH4 : Rat := ((1208822932745103715455901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082F01AtanP1 : Rat := ((125750618308894639225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082F01AtanP2 : Rat := ((15813218005069307654277480241942908600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082F01AtanP3 : Rat := ((1988521941590810841019681492895683564623129401487208984515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082F01AtanP4 : Rat := ((250057863675848134118014735206788163656223034585010178460873872130382595750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082F01AtanP5 : Rat := ((31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082F01AtanP6 : Rat := ((3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082F01AtanH6_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 6 0 = q11EdgeS004G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082F01AtanH5_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 5 1 = q11EdgeS004G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-125750618308894639225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH6)) = q11EdgeS004G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 5 0 q11EdgeS004G028082F01AtanH6 q11EdgeS004G028082F01AtanH5 q11EdgeS004G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38cb3647aff552aa : q11EdgeS004G028082F01AtanH4 = N3.frac (1208822932745103715455901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanH4_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 4 2 = q11EdgeS004G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH4 = N3.frac (1208822932745103715455901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cb3647aff552aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-125750618308894639225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-11431874391717694475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH5) = N3.frac (-11431874391717694475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-11431874391717694475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208822932745103715455901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH5)) = N3.frac (1208822932745103715455901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208822932745103715455901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208822932745103715455901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH5)) = q11EdgeS004G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 4 1 q11EdgeS004G028082F01AtanH5 q11EdgeS004G028082F01AtanH4 q11EdgeS004G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_584be5d68051cc89 : q11EdgeS004G028082F01AtanH3 = N3.frac (13152450664359595586766434327771572747732846669709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanH3_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 3 3 = q11EdgeS004G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH3 = N3.frac (13152450664359595586766434327771572747732846669709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_584be5d68051cc89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH4 = N3.frac (1208822932745103715455901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38cb3647aff552aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-125750618308894639225 : Int) * (1208822932745103715455901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-152010231218668152389880953567775595792316725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH4) = N3.frac (-152010231218668152389880953567775595792316725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-152010231218668152389880953567775595792316725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13152450664359595586766434327771572747732846669709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH4)) = N3.frac (13152450664359595586766434327771572747732846669709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13152450664359595586766434327771572747732846669709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13152450664359595586766434327771572747732846669709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH4)) = q11EdgeS004G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 3 2 q11EdgeS004G028082F01AtanH4 q11EdgeS004G028082F01AtanH3 q11EdgeS004G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c05542d8deabc539 : q11EdgeS004G028082F01AtanH2 = N3.frac (111303095437021610507636952943889792448372105408515309720466770659981368263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanH2_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 2 4 = q11EdgeS004G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH2 = N3.frac (111303095437021610507636952943889792448372105408515309720466770659981368263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05542d8deabc539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH3 = N3.frac (13152450664359595586766434327771572747732846669709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_584be5d68051cc89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-125750618308894639225 : Int) * (13152450664359595586766434327771572747732846669709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-1653928803320451222157920582814809751876018929736928238884004290735525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH3) = N3.frac (-1653928803320451222157920582814809751876018929736928238884004290735525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-1653928803320451222157920582814809751876018929736928238884004290735525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111303095437021610507636952943889792448372105408515309720466770659981368263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH3)) = N3.frac (111303095437021610507636952943889792448372105408515309720466770659981368263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111303095437021610507636952943889792448372105408515309720466770659981368263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111303095437021610507636952943889792448372105408515309720466770659981368263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH3)) = q11EdgeS004G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 2 3 q11EdgeS004G028082F01AtanH3 q11EdgeS004G028082F01AtanH2 q11EdgeS004G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6342645213ce1356 : q11EdgeS004G028082F01AtanH1 = N3.frac (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanH1_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 1 5 = q11EdgeS004G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH1 = N3.frac (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6342645213ce1356
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH2 = N3.frac (111303095437021610507636952943889792448372105408515309720466770659981368263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c05542d8deabc539
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-125750618308894639225 : Int) * (111303095437021610507636952943889792448372105408515309720466770659981368263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-2799286614179875422067034927723209282231132891116394719705422299589928729834719285764249983235 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH2) = N3.frac (-2799286614179875422067034927723209282231132891116394719705422299589928729834719285764249983235) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-2799286614179875422067034927723209282231132891116394719705422299589928729834719285764249983235 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH2)) = N3.frac (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH2)) = q11EdgeS004G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 1 4 q11EdgeS004G028082F01AtanH2 q11EdgeS004G028082F01AtanH1 q11EdgeS004G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2707cec601ae3902 : q11EdgeS004G028082F01AtanH0 = N3.frac (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanH0_exact : hsum (-q11EdgeS004G028082F01AtanDown ^ 2) 0 6 = q11EdgeS004G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge8 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (-125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082F01AtanH0 = N3.frac (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2707cec601ae3902
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082F01AtanH1 = N3.frac (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6342645213ce1356
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-125750618308894639225 : Int) * (44852928467724931854873388794632871197374563836598591774168168341967024312663616831196439575684861 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-5640283487781032391980839834528184125955529744771633597029217462155117677409445444545185475898090971829785220889272725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH1) = N3.frac (-5640283487781032391980839834528184125955529744771633597029217462155117677409445444545185475898090971829785220889272725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-5640283487781032391980839834528184125955529744771633597029217462155117677409445444545185475898090971829785220889272725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH1)) = N3.frac (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082F01AtanDown ^ 2)) * q11EdgeS004G028082F01AtanH1)) = q11EdgeS004G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082F01AtanDown ^ 2) 0 5 q11EdgeS004G028082F01AtanH1 q11EdgeS004G028082F01AtanH0 q11EdgeS004G028082F01AtanH1_exact hBridge33
theorem q11EdgeS004G028082F01AtanP0_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_366fc3936f9097e8 : q11EdgeS004G028082F01AtanP1 = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP1_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP1 = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_366fc3936f9097e8
  have hBridge2 : q11EdgeS004G028082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP0 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125750618308894639225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (125750618308894639225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP0 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 0 q11EdgeS004G028082F01AtanP0 q11EdgeS004G028082F01AtanP1 q11EdgeS004G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_15265cbfdbdeacb4 : q11EdgeS004G028082F01AtanP2 = N3.frac (15813218005069307654277480241942908600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP2_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP2 = N3.frac (15813218005069307654277480241942908600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15265cbfdbdeacb4
  have hBridge2 : q11EdgeS004G028082F01AtanP1 = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_366fc3936f9097e8
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125750618308894639225 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15813218005069307654277480241942908600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP1 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (15813218005069307654277480241942908600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15813218005069307654277480241942908600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15813218005069307654277480241942908600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP1 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 1 q11EdgeS004G028082F01AtanP1 q11EdgeS004G028082F01AtanP2 q11EdgeS004G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38cdd625d1ebb39d : q11EdgeS004G028082F01AtanP3 = N3.frac (1988521941590810841019681492895683564623129401487208984515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP3_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP3 = N3.frac (1988521941590810841019681492895683564623129401487208984515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38cdd625d1ebb39d
  have hBridge2 : q11EdgeS004G028082F01AtanP2 = N3.frac (15813218005069307654277480241942908600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_15265cbfdbdeacb4
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15813218005069307654277480241942908600625 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1988521941590810841019681492895683564623129401487208984515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP2 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (1988521941590810841019681492895683564623129401487208984515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1988521941590810841019681492895683564623129401487208984515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1988521941590810841019681492895683564623129401487208984515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP2 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 2 q11EdgeS004G028082F01AtanP2 q11EdgeS004G028082F01AtanP3 q11EdgeS004G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_356925617d682ec2 : q11EdgeS004G028082F01AtanP4 = N3.frac (250057863675848134118014735206788163656223034585010178460873872130382595750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP4_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP4 = N3.frac (250057863675848134118014735206788163656223034585010178460873872130382595750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356925617d682ec2
  have hBridge2 : q11EdgeS004G028082F01AtanP3 = N3.frac (1988521941590810841019681492895683564623129401487208984515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38cdd625d1ebb39d
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1988521941590810841019681492895683564623129401487208984515625 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (250057863675848134118014735206788163656223034585010178460873872130382595750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP3 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (250057863675848134118014735206788163656223034585010178460873872130382595750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250057863675848134118014735206788163656223034585010178460873872130382595750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (250057863675848134118014735206788163656223034585010178460873872130382595750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP3 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 3 q11EdgeS004G028082F01AtanP3 q11EdgeS004G028082F01AtanP4 q11EdgeS004G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6432d3787515fdfb : q11EdgeS004G028082F01AtanP5 = N3.frac (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP5_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP5 = N3.frac (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6432d3787515fdfb
  have hBridge2 : q11EdgeS004G028082F01AtanP4 = N3.frac (250057863675848134118014735206788163656223034585010178460873872130382595750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_356925617d682ec2
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250057863675848134118014735206788163656223034585010178460873872130382595750390625 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP4 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP4 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 4 q11EdgeS004G028082F01AtanP4 q11EdgeS004G028082F01AtanP5 q11EdgeS004G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b62f0e466380e97 : q11EdgeS004G028082F01AtanP6 = N3.frac (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanP6_exact : (q11EdgeS004G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G028082F01AtanP6 = N3.frac (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b62f0e466380e97
  have hBridge2 : q11EdgeS004G028082F01AtanP5 = N3.frac (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6432d3787515fdfb
  have hBridge3 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11213858315 : Int) * (11213858315 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (125750618308894639225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082F01AtanDown ^ 2) = (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanDown) := pow_two q11EdgeS004G028082F01AtanDown
  have hBridge10 : (q11EdgeS004G028082F01AtanDown ^ 2) = N3.frac (125750618308894639225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31444930970239188125012579619633544579789921728489674672016594909073088501999108910692180262197265625 : Int) * (125750618308894639225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082F01AtanP5 * (q11EdgeS004G028082F01AtanDown ^ 2)) = N3.frac (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082F01AtanP5 * (q11EdgeS004G028082F01AtanDown ^ 2)) = q11EdgeS004G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082F01AtanDown ^ 2) 5 q11EdgeS004G028082F01AtanP5 q11EdgeS004G028082F01AtanP6 q11EdgeS004G028082F01AtanP5_exact hBridge19
def q11EdgeS004G028082F01AtanSeries : QI := ⟨((28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235 : Rat) / (819 * 2 ^ 520)), ((28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS004G028082F01AtanShifted : QI := ⟨((342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559 : Rat) / (390529632568359375 * 2 ^ 520)), ((342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G028082F01AtanPositive : QI := ⟨((1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Rat) / (390529632568359375 * 2 ^ 520)), ((1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G028082F01AtanValue : QI := ⟨((1446538467989 : Rat) / 1099511627776), ((1446538467991 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_77dd934f551a1e63 : q11EdgeS004G028082F01AtanSeries.lo = N3.frac (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_611c914c9069059f : q11EdgeS004G028082F01AtanSeries.hi = N3.frac (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanSeries_exact : atser q11EdgeS004G028082F01AtanRatio = q11EdgeS004G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082F01AtanRatio q11EdgeS004G028082F01AtanDown q11EdgeS004G028082F01AtanUp q11EdgeS004G028082F01AtanH0 q11EdgeS004G028082F01AtanP6 q11EdgeS004G028082F01AtanSeries
    q11EdgeS004G028082F01AtanDown_exact q11EdgeS004G028082F01AtanUp_exact q11EdgeS004G028082F01AtanH0_exact q11EdgeS004G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01AtanDown = N3.frac (11213858315) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082F01AtanUp = N3.frac (2803464579) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G028082F01AtanH0 = N3.frac (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2707cec601ae3902
  have hBridge7 : q11EdgeS004G028082F01AtanP6 = N3.frac (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b62f0e466380e97
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11213858315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11213858315 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (11213858315 : Int) * (162676102035987460115930926996355219898645509418496309674734510244598645069383585816223112071172785289490070049062202809963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (1824226759468046408856762889663735957354079403030015657042836533123845199849040875729769607194497810120257904129608640932719952392345 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) = N3.frac (1824226759468046408856762889663735957354079403030015657042836533123845199849040875729769607194497810120257904129608640932719952392345) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11213858315 : Int) * (3954219512188088122045656372775788144632424447211366895237840578021780973946185532950358913978451957373996521015869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) = N3.frac (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat)) = N3.frac (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((1824226759468046408856762889663735957354079403030015657042836533123845199849040875729769607194497810120257904129608640932719952392345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) - ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat))) = N3.frac (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((1824226759468046408856762889663735957354079403030015657042836533123845199849040875729769607194497810120257904129608640932719952392345 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (44342057356085635831354418525484511516364735505970465220678592468493954825795231001208088789751633213026416451974876409549560546875 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (28669612794587010958477198481455888382480652348936173864235509052669177391461266029010972338763145265627821224863692007352007838273293376249328894479720548485 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) + ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat))) = N3.frac (28669612794587010958477198481455888382480652348936173864235509052669177391461266029010972338763145265627821224863692007352007838273293376249328894479720548485) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2803464579 : Int) * 1099511627776 - (11213858315 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082F01AtanUp - q11EdgeS004G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((28669612794587010958477198481455888382480652348936173864235509052669177391461266029010972338763145265627821224863692007352007838273293376249328894479720548485 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) + ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F01AtanUp - q11EdgeS004G028082F01AtanDown)) = N3.frac (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082F01AtanSeries.lo = N3.frac (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dd934f551a1e63
  have hBridge52 : q11EdgeS004G028082F01AtanSeries.hi = N3.frac (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_611c914c9069059f
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) - ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat))) = q11EdgeS004G028082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanH0) + ((q11EdgeS004G028082F01AtanDown * q11EdgeS004G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G028082F01AtanUp - q11EdgeS004G028082F01AtanDown)) = q11EdgeS004G028082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_839fdaa2af2f8405 : q11EdgeS004G028082F01AtanShifted.lo = N3.frac (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a938d98ecacd19c : q11EdgeS004G028082F01AtanShifted.hi = N3.frac (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanShifted_exact : atanS q11EdgeS004G028082F01AtanReduced = q11EdgeS004G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082F01AtanReduced q11EdgeS004G028082F01AtanRatio q11EdgeS004G028082F01AtanIndex q11EdgeS004G028082F01AtanSeries q11EdgeS004G028082F01AtanShifted
    q11EdgeS004G028082F01AtanIndex_exact q11EdgeS004G028082F01AtanRatio_exact q11EdgeS004G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082F01AtanSeries.lo = N3.frac (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77dd934f551a1e63
  have hBridge9 : q11EdgeS004G028082F01AtanSeries.hi = N3.frac (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_611c914c9069059f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (28669612794587010958477192894356661515690537598279439653187057990712503639182648223508321308524837215428715072644504498646222996944820427414901291235091642235 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G028082F01AtanSeries.lo) = N3.frac (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (28669612797143723021185996118957416513681255553344275743078120425222826941394445483104360381641675964036821149243590263940439862424665268330666000145572202629 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753 : Int) * 1000000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G028082F01AtanSeries.hi) = N3.frac (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082F01AtanShifted.lo = N3.frac (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_839fdaa2af2f8405
  have hBridge21 : q11EdgeS004G028082F01AtanShifted.hi = N3.frac (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a938d98ecacd19c
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G028082F01AtanSeries.lo) = q11EdgeS004G028082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G028082F01AtanSeries.hi) = q11EdgeS004G028082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_02706bdf92fbf42c : q11EdgeS004G028082F01AtanPositive.lo = N3.frac (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e731bc4e79cf0bf : q11EdgeS004G028082F01AtanPositive.hi = N3.frac (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082F01AtanPositive_exact : atanP q11EdgeS004G028082F01AtanMagnitude = q11EdgeS004G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082F01AtanMagnitude q11EdgeS004G028082F01AtanReduced q11EdgeS004G028082F01AtanShifted q11EdgeS004G028082F01AtanPositive
    q11EdgeS004G028082F01AtanReduced_exact q11EdgeS004G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01AtanMagnitude = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (21090179850732855539221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15588509501582855539220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082F01AtanShifted.lo = N3.frac (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_839fdaa2af2f8405
  have hBridge24 : q11EdgeS004G028082F01AtanShifted.hi = N3.frac (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a938d98ecacd19c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (342053231821383047157582716144550948839550995646165029164093136346477137666309525026910904910055889585387611659572527641686005459373819154813940594872142573485046202993511753 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F01AtanShifted.hi) = N3.frac (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (342053231820163911840576093587746423295116975265423672726965674939136281861624951456340436512763028097380789825818552228449090565026882135633562817256476903244406454815781559 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F01AtanShifted.lo) = N3.frac (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082F01AtanPositive.lo = N3.frac (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02706bdf92fbf42c
  have hBridge46 : q11EdgeS004G028082F01AtanPositive.hi = N3.frac (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e731bc4e79cf0bf
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082F01AtanShifted.hi) = q11EdgeS004G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082F01AtanShifted.lo) = q11EdgeS004G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082F01AtanValue_exact : atanI q11EdgeS004G028082F01AtanArgument = q11EdgeS004G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082F01AtanArgument q11EdgeS004G028082F01AtanMagnitude q11EdgeS004G028082F01AtanPositive q11EdgeS004G028082F01AtanValue
    q11EdgeS004G028082F01AtanMagnitude_exact q11EdgeS004G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01AtanArgument = N3.frac (21090179850732855539221) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (21090179850732855539221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21090179850732855539221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082F01AtanPositive.lo = N3.frac (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02706bdf92fbf42c
  have hBridge10 : q11EdgeS004G028082F01AtanPositive.hi = N3.frac (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e731bc4e79cf0bf
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1446538467989 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 922623177933063105403655303706582083341195492771523234028206163118508906659428804876394307408880597259707038855276650777653823336176875397937327570193725970268836105899999232 rfl
  have hInt13 : (1763526129856843946476323522752303456335851987438555567007523438805578967259572443392053272153570233277037554340232299122880286855147280427650038675911034166831764681747034807 : Int) * 1099511627776 < ((1446538467989 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 417830276000406990366745877144319769491519425083111797265201652116857882968285425348304795398577155093581058294959198300620643219363193057400704477655746029731163894100000767 rfl
  have hBridge14 : (rdn q11EdgeS004G028082F01AtanPositive.lo) = N3.frac (1446538467989) 1099511627776 := root129_rdn_cert (1446538467989 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1446538467991 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 922623188249975148299192704303364671559006957573682976089301954379813557784268648213832342647293664967842933035813805932866365431222450366316855617028052983028829858494939135 rfl
  have hInt17 : (1763526129858063081800032412578775332359138013723551432708814474802192998220724056038800574499001665916167871688023563297883642235245396692221788786304400179349094590164012361 : Int) * 1099511627776 ≤ (1446538467991 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 417830265683494947471208476547537181273707960280952055204105860855553231843445582010866760160164087385445164114422043145408101124317618089021176430821419016971170141505060864 rfl
  have hBridge18 : (rup q11EdgeS004G028082F01AtanPositive.hi) = N3.frac (1446538467991) 1099511627776 := root129_rup_cert (1446538467991 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082F01AtanValue.lo = N3.frac (1446538467989) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082F01AtanValue.hi = N3.frac (1446538467991) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446538467989 : Int) * 1099511627776 = (1446538467989 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082F01AtanPositive.lo) = q11EdgeS004G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1446538467991 : Int) * 1099511627776 = (1446538467991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082F01AtanPositive.hi) = q11EdgeS004G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082F01 : EV := ⟨⟨((2289956355961 : Rat) / 1099511627776), ((2289956355977 : Rat) / 1099511627776)⟩, ⟨((2780799227739 : Rat) / 2199023255552), ((2780799227747 : Rat) / 2199023255552)⟩, ⟨((1446538467989 : Rat) / 1099511627776), ((1446538467991 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082F01AtU_exact : edge q11EdgeS004G028082F01U q11EdgeS004G028082Y = q11EdgeS004G028082F01 := by
  refine q11Edge082_exact q11EdgeS004G028082F01U q11EdgeS004G028082Y q11EdgeS004G028082F01LogArgument q11EdgeS004G028082F01AtanArgument q11EdgeS004G028082F01LogValue q11EdgeS004G028082F01AtanValue q11EdgeS004G028082F01
    q11EdgeS004G028082F01LogArgument_exact q11EdgeS004G028082F01AtanArgument_exact q11EdgeS004G028082F01LogValue_exact q11EdgeS004G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082F01U = N3.frac (21090179850732855539221) (6154378315848907645000) := rfl
  have hBridge5 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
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
  have hInt17 : 0 < (6154378315848907645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6154378315848907644999 rfl
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (21090179850732855539221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21090179850732855539221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082F01LogValue.lo = N3.frac (2780799227739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G028082F01LogValue.hi = N3.frac (2780799227747) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2780799227739 : Int) * (2199023255552 : Int) = (2780799227739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) = N3.frac (2780799227739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2780799227747 : Int) * (2199023255552 : Int) = (2780799227747 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) = N3.frac (2780799227747) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082F01AtanValue.lo = N3.frac (1446538467989) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082F01AtanValue.hi = N3.frac (1446538467991) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2780799227739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (581775972187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (581775972187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21090179850732855539221 : Int) * (581775972187 : Int) * (13533621040016699808050881495040000 : Int) = (12269759886258785575752925383646327 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (12269759886258785575752925383646327) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (1446538467989 : Int) * (10573141437513046725039751168 : Int) = (12434965309749918325561484375 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.lo) = N3.frac (12434965309749918325561484375) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((12269759886258785575752925383646327 : Int) * 10573141437513046725039751168 + (12434965309749918325561484375 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (28186515482738681032471625383646327 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.lo)) = N3.frac (28186515482738681032471625383646327) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2780799227747 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (581775972195 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (581775972195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21090179850732855539221 : Int) * (581775972195 : Int) * (2706724208003339961610176299008000 : Int) = (2453951977285501402911757645592019 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (2453951977285501402911757645592019) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (1446538467991 : Int) * (10573141437513046725039751168 : Int) = (12434965309767111045402578125 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.hi) = N3.frac (12434965309767111045402578125) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2706724208003339961610176299008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2453951977285501402911757645592019 : Int) * 10573141437513046725039751168 + (12434965309767111045402578125 : Int) * 2706724208003339961610176299008000) * (2706724208003339961610176299008000 : Int) = (5637303096585881830534817645592019 : Int) * 2706724208003339961610176299008000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.hi)) = N3.frac (5637303096585881830534817645592019) (2706724208003339961610176299008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2289956355961 : Int) * 13533621040016699808050881495040000 ≤ (28186515482738681032471625383646327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5672761422688379649807394120138752 rfl
  have hInt80 : (28186515482738681032471625383646327 : Int) * 1099511627776 < ((2289956355961 : Int)+1) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7860859617328320158243487374901247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.lo))) = N3.frac (2289956355961) 1099511627776 := root129_rdn_cert (2289956355961 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2706724208003339961610176299008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2289956355977 : Int)-1) * 2706724208003339961610176299008000 < (5637303096585881830534817645592019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475246345780879032926818212511743 rfl
  have hInt84 : (5637303096585881830534817645592019 : Int) * 1099511627776 ≤ (2289956355977 : Int) * 2706724208003339961610176299008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231477862222460928683358086496256 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.hi))) = N3.frac (2289956355977) 1099511627776 := root129_rup_cert (2289956355977 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082F01.g.lo = N3.frac (2289956355961) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2289956355961 : Int) * 1099511627776 = (2289956355961 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.lo))) = q11EdgeS004G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082F01.g.hi = N3.frac (2289956355977) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2289956355977 : Int) * 1099511627776 = (2289956355977 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082F01AtanValue.hi))) = q11EdgeS004G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082F01.l.lo = N3.frac (2780799227739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2780799227739 : Int) * 2199023255552 = (2780799227739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.lo) = q11EdgeS004G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082F01.l.hi = N3.frac (2780799227747) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2780799227747 : Int) * 2199023255552 = (2780799227747 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082F01LogValue.hi) = q11EdgeS004G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082F01.a.lo = N3.frac (1446538467989) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1446538467989 : Int) * 1099511627776 = (1446538467989 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082F01AtanValue.lo = q11EdgeS004G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082F01.a.hi = N3.frac (1446538467991) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1446538467991 : Int) * 1099511627776 = (1446538467991 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082F01AtanValue.hi = q11EdgeS004G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082F01_exact : edge (q11EdgeS004G028082X + frequencyEdge 1) q11EdgeS004G028082Y = q11EdgeS004G028082F01 := by
  rw [q11EdgeS004G028082F01U_exact]
  exact q11EdgeS004G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
