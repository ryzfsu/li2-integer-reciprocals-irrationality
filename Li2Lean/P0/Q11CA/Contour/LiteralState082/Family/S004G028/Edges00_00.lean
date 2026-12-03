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
def q11EdgeS004G028082P00U : Rat := ((10320017797997267160471 : Rat) / 6154378315848907645000)
def q11EdgeS004G028082P00LogArgument : Rat := ((136771143981696645804565791594127891264941841 : Rat) / 37876372454591236829372080539739446025000000)
def q11EdgeS004G028082P00AtanArgument : Rat := ((10320017797997267160471 : Rat) / 5501670349150000000000)
theorem q11EdgeS004G028082P00U_exact : q11EdgeS004G028082X - pinnedEdge 0 = q11EdgeS004G028082P00U := by
  have hBridge1 : q11EdgeS004G028082X = N3.frac (11858612376959494071721) (6154378315848907645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11858612376959494071721 : Int) * 32 - (8 : Int) * 6154378315848907645000) * (6154378315848907645000 : Int) = (10320017797997267160471 : Int) * 6154378315848907645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G028082X - pinnedEdge 0) = N3.frac (10320017797997267160471) (6154378315848907645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G028082P00U = N3.frac (10320017797997267160471) (6154378315848907645000) := rfl
  have hInt9 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10320017797997267160471 : Int) * 6154378315848907645000 = (10320017797997267160471 : Int) * 6154378315848907645000 := rfl
  have hBridge12 : (q11EdgeS004G028082X - pinnedEdge 0) = q11EdgeS004G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G028082P00LogArgument_exact : q11EdgeS004G028082P00U ^ 2 + q11EdgeS004G028082Y ^ 2 = q11EdgeS004G028082P00LogArgument := by
  have hBridge1 : q11EdgeS004G028082P00U = N3.frac (10320017797997267160471) (6154378315848907645000) := rfl
  have hInt2 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10320017797997267160471 : Int) * (10320017797997267160471 : Int) * (37876372454591236829372080539739446025000000 : Int) = (106502767350980362898843291594127891264941841 : Int) * 6154378315848907645000 * 6154378315848907645000 := rfl
  have hBridge6 : (q11EdgeS004G028082P00U * q11EdgeS004G028082P00U) = N3.frac (106502767350980362898843291594127891264941841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00U ^ 2) = (q11EdgeS004G028082P00U * q11EdgeS004G028082P00U) := pow_two q11EdgeS004G028082P00U
  have hBridge8 : (q11EdgeS004G028082P00U ^ 2) = N3.frac (106502767350980362898843291594127891264941841) (37876372454591236829372080539739446025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((106502767350980362898843291594127891264941841 : Int) * 1515054898183649473174883221589577841 + (1210735065228651316228900000000000000 : Int) * 37876372454591236829372080539739446025000000) * (37876372454591236829372080539739446025000000 : Int) = (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 * 1515054898183649473174883221589577841 := rfl
  have hBridge21 : ((q11EdgeS004G028082P00U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G028082P00LogArgument = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := rfl
  have hInt23 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 = (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 := rfl
  have hBridge26 : ((q11EdgeS004G028082P00U ^ 2) + (q11EdgeS004G028082Y ^ 2)) = q11EdgeS004G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G028082P00AtanArgument_exact : q11EdgeS004G028082P00U / q11EdgeS004G028082Y = q11EdgeS004G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G028082P00U = N3.frac (10320017797997267160471) (6154378315848907645000) := rfl
  have hBridge2 : q11EdgeS004G028082Y = N3.frac (1100334069830000000) (1230875663169781529) := rfl
  have hInt3 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1100334069830000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10320017797997267160471 : Int) * 1230875663169781529 * (5501670349150000000000 : Int) = (10320017797997267160471 : Int) * 6154378315848907645000 * (1100334069830000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G028082P00U / q11EdgeS004G028082Y) = N3.frac (10320017797997267160471) (5501670349150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G028082P00AtanArgument = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hInt10 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10320017797997267160471 : Int) * 5501670349150000000000 = (10320017797997267160471 : Int) * 5501670349150000000000 := rfl
  have hBridge13 : (q11EdgeS004G028082P00U / q11EdgeS004G028082Y) = q11EdgeS004G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G028082P00LogK : Int := 2
def q11EdgeS004G028082P00LogDown : Rat := ((496290475455 : Rat) / 549755813888)
def q11EdgeS004G028082P00LogUp : Rat := ((992580950911 : Rat) / 1099511627776)
def q11EdgeS004G028082P00LogY : Rat := ((-53465338433 : Rat) / 1046046289343)
theorem q11EdgeS004G028082P00LogK_exact : logRed q11EdgeS004G028082P00LogArgument = q11EdgeS004G028082P00LogK := by
  have hBridge1 : q11EdgeS004G028082P00LogArgument = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := rfl
  have hInt2 : (37876372454591236829372080539739446025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-693541466829540551385740730153492042900239 : Int) * 136771143981696645804565791594127891264941841 + (2504370235844008927249479032403708990422292 : Int) * 37876372454591236829372080539739446025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G028082P00LogArgument.num = (136771143981696645804565791594127891264941841 : Int) ∧ q11EdgeS004G028082P00LogArgument.den = (37876372454591236829372080539739446025000000 : Nat) := N3.canonical hInt2 (-693541466829540551385740730153492042900239) (2504370235844008927249479032403708990422292) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 136771143981696645804565791594127891264941841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (136771143981696645804565791594127891264941841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 136771143981696645804565791594127891264941841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37876372454591236829372080539739446025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37876372454591236829372080539739446025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37876372454591236829372080539739446025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136771143981696645804565791594127891264941841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G028082P00LogArgument / pow2z (2 : Int)) = N3.frac (136771143981696645804565791594127891264941841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (136771143981696645804565791594127891264941841 : Int) * 3 ≤ (4 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195708527328369851856255913853447462605174477 rfl
  have hBridge42 : (q11EdgeS004G028082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (151505489818364947317488322158957784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151505489818364947317488322158957784099999999 rfl
  have hInt45 : (2 : Int) * 151505489818364947317488322158957784100000000 ≤ (136771143981696645804565791594127891264941841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107302452308360042778720730464468105594825523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G028082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G028082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 136771143981696645804565791594127891264941841 : Int) - (Nat.log2 37876372454591236829372080539739446025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G028082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G028082P00LogDown_exact : rdn (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK) = q11EdgeS004G028082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogArgument = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136771143981696645804565791594127891264941841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK) = N3.frac (136771143981696645804565791594127891264941841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992580950910 : Int) * 151505489818364947317488322158957784100000000 ≤ (136771143981696645804565791594127891264941841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102942389012842207186794131314056748880175616 rfl
  have hInt18 : (136771143981696645804565791594127891264941841 : Int) * 1099511627776 < ((992580950910 : Int)+1) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48563100805522740130694190844901035219824383 rfl
  have hBridge19 : (rdn (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK)) = N3.frac (992580950910) 1099511627776 := root129_rdn_cert (992580950910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P00LogDown = N3.frac (496290475455) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992580950910 : Int) * 549755813888 = (496290475455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK)) = q11EdgeS004G028082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P00LogUp_exact : rup (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK) = q11EdgeS004G028082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogArgument = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := rfl
  have hInt10 : (37876372454591236829372080539739446025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151505489818364947317488322158957784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136771143981696645804565791594127891264941841 : Int) * 1 * (151505489818364947317488322158957784100000000 : Int) = (136771143981696645804565791594127891264941841 : Int) * 37876372454591236829372080539739446025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK) = N3.frac (136771143981696645804565791594127891264941841) (151505489818364947317488322158957784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151505489818364947317488322158957784100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992580950911 : Int)-1) * 151505489818364947317488322158957784100000000 < (136771143981696645804565791594127891264941841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102942389012842207186794131314056748880175615 rfl
  have hInt18 : (136771143981696645804565791594127891264941841 : Int) * 1099511627776 ≤ (992580950911 : Int) * 151505489818364947317488322158957784100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48563100805522740130694190844901035219824384 rfl
  have hBridge19 : (rup (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK)) = N3.frac (992580950911) 1099511627776 := root129_rup_cert (992580950911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G028082P00LogUp = N3.frac (992580950911) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992580950911 : Int) * 1099511627776 = (992580950911 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G028082P00LogArgument / pow2z q11EdgeS004G028082P00LogK)) = q11EdgeS004G028082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G028082P00LogY_exact : logCoordinate q11EdgeS004G028082P00LogDown = q11EdgeS004G028082P00LogY := by
  have hBridge1 : q11EdgeS004G028082P00LogDown = N3.frac (496290475455) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((496290475455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53465338433 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G028082P00LogDown - (1 : Rat)) = N3.frac (-53465338433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((496290475455 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1046046289343 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G028082P00LogDown + (1 : Rat)) = N3.frac (1046046289343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53465338433 : Int) * 549755813888 * (1046046289343 : Int) = (-53465338433 : Int) * 549755813888 * (1046046289343 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G028082P00LogDown - (1 : Rat)) / (q11EdgeS004G028082P00LogDown + (1 : Rat))) = N3.frac (-53465338433) (1046046289343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G028082P00LogDown = ((q11EdgeS004G028082P00LogDown - (1 : Rat)) / (q11EdgeS004G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G028082P00LogDown = N3.frac (-53465338433) (1046046289343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt23 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53465338433 : Int) * 1046046289343 = (-53465338433 : Int) * 1046046289343 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G028082P00LogDown = q11EdgeS004G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G028082P00LogH0 : Rat := ((5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132 : Rat) / 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785)
def q11EdgeS004G028082P00LogH1 : Rat := ((1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923 : Rat) / 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465)
def q11EdgeS004G028082P00LogH2 : Rat := ((909598939452004137712407874840713524471907346649780916987261495467860662112 : Rat) / 4539506667793028138744743104505240372261439866059007952222954772254981035785)
def q11EdgeS004G028082P00LogH3 : Rat := ((118774231596472204765973361306640452663798381070319 : Rat) / 829730104443301466669366747632498328474861574586293)
def q11EdgeS004G028082P00LogH4 : Rat := ((12062068115654649071147540 : Rat) / 108327071105377668261793251)
def q11EdgeS004G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P00LogP1 : Rat := ((2858542413755226895489 : Rat) / 1094212839448259275371649)
def q11EdgeS004G028082P00LogP2 : Rat := ((8171264731237558793957617413583952928549121 : Rat) / 1197301738013422029825926042759737847727072979201)
def q11EdgeS004G028082P00LogP3 : Rat := ((23357906808264766686300276990072814193557435439665835489869815169 : Rat) / 1310102934428002348844081704041916413351064896409526104537649284922072449)
def q11EdgeS004G028082P00LogP4 : Rat := ((66769567307966813950265984341406587469005793291252010406784873213649040815854109872641 : Rat) / 1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401)
def q11EdgeS004G028082P00LogP5 : Rat := ((190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449 : Rat) / 1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249)
def q11EdgeS004G028082P00LogP6 : Rat := ((545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561 : Rat) / 1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601)
theorem q11EdgeS004G028082P00LogH6_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 6 0 = q11EdgeS004G028082P00LogH6 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G028082P00LogH5_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 5 1 = q11EdgeS004G028082P00LogH5 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1094212839448259275371649 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH6)) = q11EdgeS004G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 5 0 q11EdgeS004G028082P00LogH6 q11EdgeS004G028082P00LogH5 q11EdgeS004G028082P00LogH6_exact hBridge32
theorem q11EdgeS004G028082P00LogH4_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 4 2 = q11EdgeS004G028082P00LogH4 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH4 = N3.frac (12062068115654649071147540) (108327071105377668261793251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12036341233930852029088139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (1 : Int) * (12036341233930852029088139 : Int) = (2858542413755226895489 : Int) * 1094212839448259275371649 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH5) = N3.frac (2858542413755226895489) (12036341233930852029088139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12036341233930852029088139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108327071105377668261793251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12036341233930852029088139 + (2858542413755226895489 : Int) * 9) * (108327071105377668261793251 : Int) = (12062068115654649071147540 : Int) * 9 * 12036341233930852029088139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH5)) = N3.frac (12062068115654649071147540) (108327071105377668261793251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108327071105377668261793251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108327071105377668261793251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12062068115654649071147540 : Int) * 108327071105377668261793251 = (12062068115654649071147540 : Int) * 108327071105377668261793251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH5)) = q11EdgeS004G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 4 1 q11EdgeS004G028082P00LogH5 q11EdgeS004G028082P00LogH4 q11EdgeS004G028082P00LogH5_exact hBridge32
theorem q11EdgeS004G028082P00LogH3_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 3 3 = q11EdgeS004G028082P00LogH3 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH3 = N3.frac (118774231596472204765973361306640452663798381070319) (829730104443301466669366747632498328474861574586293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH4 = N3.frac (12062068115654649071147540) (108327071105377668261793251) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108327071105377668261793251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118532872063328780952766678233214046924980224940899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (12062068115654649071147540 : Int) * (118532872063328780952766678233214046924980224940899 : Int) = (34479933306203401886669010489486534116879447060 : Int) * 1094212839448259275371649 * 108327071105377668261793251 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH4) = N3.frac (34479933306203401886669010489486534116879447060) (118532872063328780952766678233214046924980224940899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118532872063328780952766678233214046924980224940899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (829730104443301466669366747632498328474861574586293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118532872063328780952766678233214046924980224940899 + (34479933306203401886669010489486534116879447060 : Int) * 7) * (829730104443301466669366747632498328474861574586293 : Int) = (118774231596472204765973361306640452663798381070319 : Int) * 7 * 118532872063328780952766678233214046924980224940899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH4)) = N3.frac (118774231596472204765973361306640452663798381070319) (829730104443301466669366747632498328474861574586293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (829730104443301466669366747632498328474861574586293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (829730104443301466669366747632498328474861574586293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118774231596472204765973361306640452663798381070319 : Int) * 829730104443301466669366747632498328474861574586293 = (118774231596472204765973361306640452663798381070319 : Int) * 829730104443301466669366747632498328474861574586293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH4)) = q11EdgeS004G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 3 2 q11EdgeS004G028082P00LogH4 q11EdgeS004G028082P00LogH3 q11EdgeS004G028082P00LogH4_exact hBridge32
theorem q11EdgeS004G028082P00LogH2_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 2 4 = q11EdgeS004G028082P00LogH2 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH2 = N3.frac (909598939452004137712407874840713524471907346649780916987261495467860662112) (4539506667793028138744743104505240372261439866059007952222954772254981035785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH3 = N3.frac (118774231596472204765973361306640452663798381070319) (829730104443301466669366747632498328474861574586293) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (829730104443301466669366747632498328474861574586293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (907901333558605627748948620901048074452287973211801590444590954450996207157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (118774231596472204765973361306640452663798381070319 : Int) * (907901333558605627748948620901048074452287973211801590444590954450996207157 : Int) = (339521178679701992691850787933090003923874687595865308534108203372890991 : Int) * 1094212839448259275371649 * 829730104443301466669366747632498328474861574586293 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH3) = N3.frac (339521178679701992691850787933090003923874687595865308534108203372890991) (907901333558605627748948620901048074452287973211801590444590954450996207157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (907901333558605627748948620901048074452287973211801590444590954450996207157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4539506667793028138744743104505240372261439866059007952222954772254981035785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 907901333558605627748948620901048074452287973211801590444590954450996207157 + (339521178679701992691850787933090003923874687595865308534108203372890991 : Int) * 5) * (4539506667793028138744743104505240372261439866059007952222954772254981035785 : Int) = (909598939452004137712407874840713524471907346649780916987261495467860662112 : Int) * 5 * 907901333558605627748948620901048074452287973211801590444590954450996207157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH3)) = N3.frac (909598939452004137712407874840713524471907346649780916987261495467860662112) (4539506667793028138744743104505240372261439866059007952222954772254981035785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4539506667793028138744743104505240372261439866059007952222954772254981035785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4539506667793028138744743104505240372261439866059007952222954772254981035785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (909598939452004137712407874840713524471907346649780916987261495467860662112 : Int) * 4539506667793028138744743104505240372261439866059007952222954772254981035785 = (909598939452004137712407874840713524471907346649780916987261495467860662112 : Int) * 4539506667793028138744743104505240372261439866059007952222954772254981035785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH3)) = q11EdgeS004G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 2 3 q11EdgeS004G028082P00LogH3 q11EdgeS004G028082P00LogH2 q11EdgeS004G028082P00LogH3_exact hBridge32
theorem q11EdgeS004G028082P00LogH1_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 1 5 = q11EdgeS004G028082P00LogH1 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH1 = N3.frac (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923) (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH2 = N3.frac (909598939452004137712407874840713524471907346649780916987261495467860662112) (4539506667793028138744743104505240372261439866059007952222954772254981035785) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4539506667793028138744743104505240372261439866059007952222954772254981035785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (909598939452004137712407874840713524471907346649780916987261495467860662112 : Int) * (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) = (2600127147930326388684834674431099454516528722873226221970884552394972103203434007679273766012768 : Int) * 1094212839448259275371649 * 4539506667793028138744743104505240372261439866059007952222954772254981035785 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH2) = N3.frac (2600127147930326388684834674431099454516528722873226221970884552394972103203434007679273766012768) (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 + (2600127147930326388684834674431099454516528722873226221970884552394972103203434007679273766012768 : Int) * 3) * (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) = (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923 : Int) * 3 * 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH2)) = N3.frac (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923) (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923 : Int) * 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 = (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923 : Int) * 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH2)) = q11EdgeS004G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 1 4 q11EdgeS004G028082P00LogH2 q11EdgeS004G028082P00LogH1 q11EdgeS004G028082P00LogH2_exact hBridge32
theorem q11EdgeS004G028082P00LogH0_exact : hsum (q11EdgeS004G028082P00LogY ^ 2) 0 6 = q11EdgeS004G028082P00LogH0 := by
  have hBridge1 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt2 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge6 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge8 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G028082P00LogH0 = N3.frac (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132) (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G028082P00LogH1 = N3.frac (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923) (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465) := rfl
  have hInt19 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2858542413755226895489 : Int) * (1658328954034635377572832503278858375098756621751245911839222744212855579457197526010520808047165923 : Int) * (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) = (4740403651066347325437308964351997858879543490714475801814451951702837156936724706496715865347032452757289007712163221347 : Int) * 1094212839448259275371649 * 4967186480660115153552443005813281826932720279085118056851755578981381822061982276008524602843459465 := rfl
  have hBridge23 : ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH1) = N3.frac (4740403651066347325437308964351997858879543490714475801814451951702837156936724706496715865347032452757289007712163221347) (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 + (4740403651066347325437308964351997858879543490714475801814451951702837156936724706496715865347032452757289007712163221347 : Int) * 1) * (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) = (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132 : Int) * 1 * 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH1)) = N3.frac (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132) (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132 : Int) * 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 = (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132 : Int) * 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G028082P00LogY ^ 2) * q11EdgeS004G028082P00LogH1)) = q11EdgeS004G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 0 5 q11EdgeS004G028082P00LogH1 q11EdgeS004G028082P00LogH0 q11EdgeS004G028082P00LogH1_exact hBridge32
theorem q11EdgeS004G028082P00LogP0_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P00LogP0 := by
  have hBridge1 : q11EdgeS004G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G028082P00LogP1_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P00LogP1 := by
  have hBridge1 : q11EdgeS004G028082P00LogP1 = N3.frac (2858542413755226895489) (1094212839448259275371649) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2858542413755226895489 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP0 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2858542413755226895489 : Int) * 1094212839448259275371649 = (2858542413755226895489 : Int) * 1094212839448259275371649 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP0 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 0 q11EdgeS004G028082P00LogP0 q11EdgeS004G028082P00LogP1 q11EdgeS004G028082P00LogP0_exact hBridge19
theorem q11EdgeS004G028082P00LogP2_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P00LogP2 := by
  have hBridge1 : q11EdgeS004G028082P00LogP2 = N3.frac (8171264731237558793957617413583952928549121) (1197301738013422029825926042759737847727072979201) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP1 = N3.frac (2858542413755226895489) (1094212839448259275371649) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1197301738013422029825926042759737847727072979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2858542413755226895489 : Int) * (2858542413755226895489 : Int) * (1197301738013422029825926042759737847727072979201 : Int) = (8171264731237558793957617413583952928549121 : Int) * 1094212839448259275371649 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP1 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (8171264731237558793957617413583952928549121) (1197301738013422029825926042759737847727072979201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1197301738013422029825926042759737847727072979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1197301738013422029825926042759737847727072979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8171264731237558793957617413583952928549121 : Int) * 1197301738013422029825926042759737847727072979201 = (8171264731237558793957617413583952928549121 : Int) * 1197301738013422029825926042759737847727072979201 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP1 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 1 q11EdgeS004G028082P00LogP1 q11EdgeS004G028082P00LogP2 q11EdgeS004G028082P00LogP1_exact hBridge19
theorem q11EdgeS004G028082P00LogP3_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P00LogP3 := by
  have hBridge1 : q11EdgeS004G028082P00LogP3 = N3.frac (23357906808264766686300276990072814193557435439665835489869815169) (1310102934428002348844081704041916413351064896409526104537649284922072449) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP2 = N3.frac (8171264731237558793957617413583952928549121) (1197301738013422029825926042759737847727072979201) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1197301738013422029825926042759737847727072979201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310102934428002348844081704041916413351064896409526104537649284922072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8171264731237558793957617413583952928549121 : Int) * (2858542413755226895489 : Int) * (1310102934428002348844081704041916413351064896409526104537649284922072449 : Int) = (23357906808264766686300276990072814193557435439665835489869815169 : Int) * 1197301738013422029825926042759737847727072979201 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP2 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (23357906808264766686300276990072814193557435439665835489869815169) (1310102934428002348844081704041916413351064896409526104537649284922072449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310102934428002348844081704041916413351064896409526104537649284922072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310102934428002348844081704041916413351064896409526104537649284922072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23357906808264766686300276990072814193557435439665835489869815169 : Int) * 1310102934428002348844081704041916413351064896409526104537649284922072449 = (23357906808264766686300276990072814193557435439665835489869815169 : Int) * 1310102934428002348844081704041916413351064896409526104537649284922072449 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP2 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 2 q11EdgeS004G028082P00LogP2 q11EdgeS004G028082P00LogP3 q11EdgeS004G028082P00LogP2_exact hBridge19
theorem q11EdgeS004G028082P00LogP4_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P00LogP4 := by
  have hBridge1 : q11EdgeS004G028082P00LogP4 = N3.frac (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641) (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP3 = N3.frac (23357906808264766686300276990072814193557435439665835489869815169) (1310102934428002348844081704041916413351064896409526104537649284922072449) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1310102934428002348844081704041916413351064896409526104537649284922072449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23357906808264766686300276990072814193557435439665835489869815169 : Int) * (2858542413755226895489 : Int) * (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 : Int) = (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641 : Int) * 1310102934428002348844081704041916413351064896409526104537649284922072449 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP3 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641) (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641 : Int) * 1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 = (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641 : Int) * 1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP3 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 3 q11EdgeS004G028082P00LogP3 q11EdgeS004G028082P00LogP4 q11EdgeS004G028082P00LogP3_exact hBridge19
theorem q11EdgeS004G028082P00LogP5_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P00LogP5 := by
  have hBridge1 : q11EdgeS004G028082P00LogP5 = N3.frac (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449) (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP4 = N3.frac (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641) (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66769567307966813950265984341406587469005793291252010406784873213649040815854109872641 : Int) * (2858542413755226895489 : Int) * (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 : Int) = (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449 : Int) * 1433531451849961083276318327796040931293714366258331329538746198840225634072722157578217778598401 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP4 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449) (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449 : Int) * 1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 = (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449 : Int) * 1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP4 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 4 q11EdgeS004G028082P00LogP4 q11EdgeS004G028082P00LogP5 q11EdgeS004G028082P00LogP4_exact hBridge19
theorem q11EdgeS004G028082P00LogP6_exact : (q11EdgeS004G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P00LogP6 := by
  have hBridge1 : q11EdgeS004G028082P00LogP6 = N3.frac (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561) (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601) := rfl
  have hBridge2 : q11EdgeS004G028082P00LogP5 = N3.frac (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449) (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249) := rfl
  have hBridge3 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hInt4 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge8 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge10 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge9.trans hBridge8
  have hInt11 : (1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190863640097907543504454992947402438157706566395465708896019862449489453487917735607866473953789167607416449 : Int) * (2858542413755226895489 : Int) * (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 : Int) = (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561 : Int) * 1568588520367131488800027193441681825316725225497730561447657753727788834252159314120491788390370573438855807617592133249 * 1094212839448259275371649 := rfl
  have hBridge15 : (q11EdgeS004G028082P00LogP5 * (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561) (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561 : Int) * 1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 = (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561 : Int) * 1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 := rfl
  have hBridge19 : (q11EdgeS004G028082P00LogP5 * (q11EdgeS004G028082P00LogY ^ 2)) = q11EdgeS004G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00LogY ^ 2) 5 q11EdgeS004G028082P00LogP5 q11EdgeS004G028082P00LogP6 q11EdgeS004G028082P00LogP5_exact hBridge19
def q11EdgeS004G028082P00LogPositive : QI := ⟨((705876320681 : Rat) / 549755813888), ((1411752641365 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P00LogPositive_exact : logPos q11EdgeS004G028082P00LogArgument q11EdgeS004G028082P00LogK = q11EdgeS004G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G028082P00LogArgument q11EdgeS004G028082P00LogK q11EdgeS004G028082P00LogDown q11EdgeS004G028082P00LogUp q11EdgeS004G028082P00LogY q11EdgeS004G028082P00LogH0 q11EdgeS004G028082P00LogP6 q11EdgeS004G028082P00LogPositive
    q11EdgeS004G028082P00LogDown_exact q11EdgeS004G028082P00LogUp_exact q11EdgeS004G028082P00LogY_exact q11EdgeS004G028082P00LogH0_exact q11EdgeS004G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00LogDown = N3.frac (496290475455) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G028082P00LogUp = N3.frac (992580950911) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G028082P00LogY = N3.frac (-53465338433) (1046046289343) := rfl
  have hBridge7 : q11EdgeS004G028082P00LogH0 = N3.frac (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132) (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785) := rfl
  have hBridge8 : q11EdgeS004G028082P00LogP6 = N3.frac (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561) (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (496290475455 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496290475454 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1046046289343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046046289342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53465338433 : Int) * 1 < (0 : Int) * 1046046289343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53465338432 rfl
  have hBridge16 : q11EdgeS004G028082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G028082P00LogY) = N3.frac (53465338433) (1046046289343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53465338433) (1046046289343))
  have hInt18 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53465338433 : Int) * (5439899626723176956017531534239779522581332449840350871217948568618491147840668748134000762637981069418392662402668904929132 : Int) * (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) = (-290846074584305026758424079359379539546114105198799356149134019125175552481115991780030788008719759736301630170242607924481544260930156 : Int) * 1046046289343 * 5435159223072110608692094225275427524722452906349636395416134116666788310683732023427504046772634036965635373394956741707785 := rfl
  have hBridge22 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0) = N3.frac (-290846074584305026758424079359379539546114105198799356149134019125175552481115991780030788008719759736301630170242607924481544260930156) (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-290846074584305026758424079359379539546114105198799356149134019125175552481115991780030788008719759736301630170242607924481544260930156 : Int) * (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) = (-581692149168610053516848158718759079092228210397598712298268038250351104962231983560061576017439519472603260340485215848963088521860312 : Int) * 1 * 5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) = N3.frac (-581692149168610053516848158718759079092228210397598712298268038250351104962231983560061576017439519472603260340485215848963088521860312) (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1795402154567220717422014797582156786932115241402711833311495847923290659039017894552532433028465186293788774238660692039726173890341175327015997488758846143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53465338433 : Int) * (545591810463581540032999781875589499418005936086593302485461604078189363217612357320734026471817845076730925120538043710222498561 : Int) * (1795402154567220717422014797582156786932115241402711833311495847923290659039017894552532433028465186293788774238660692039726173890341175327015997488758846143 : Int) = (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 1046046289343 * 1716369698796862622142231908618119711408010339387346449351665369557722734085163411694223201643944294065475989059411908866633232852170633204857601 := rfl
  have hBridge32 : ((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) = N3.frac (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913) (1795402154567220717422014797582156786932115241402711833311495847923290659039017894552532433028465186293788774238660692039726173890341175327015997488758846143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1046046289343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53465338433 : Int) * (-53465338433 : Int) * (1094212839448259275371649 : Int) = (2858542413755226895489 : Int) * 1046046289343 * 1046046289343 := rfl
  have hBridge37 : (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) = N3.frac (2858542413755226895489) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G028082P00LogY ^ 2) = (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogY) := pow_two q11EdgeS004G028082P00LogY
  have hBridge39 : (q11EdgeS004G028082P00LogY ^ 2) = N3.frac (2858542413755226895489) (1094212839448259275371649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1094212839448259275371649 - (2858542413755226895489 : Int) * 1) * (1094212839448259275371649 : Int) = (1091354297034504048476160 : Int) * 1 * 1094212839448259275371649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2)) = N3.frac (1091354297034504048476160) (1094212839448259275371649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1795402154567220717422014797582156786932115241402711833311495847923290659039017894552532433028465186293788774238660692039726173890341175327015997488758846143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1094212839448259275371649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1790711811862810695000675210271292517097983827889639843729938316771068979759461848822969342374742876896731350825792313893382862750754596475114448898616197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1091354297034504048476160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 1094212839448259275371649 * (1790711811862810695000675210271292517097983827889639843729938316771068979759461848822969342374742876896731350825792313893382862750754596475114448898616197120 : Int) = (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 1795402154567220717422014797582156786932115241402711833311495847923290659039017894552532433028465186293788774238660692039726173890341175327015997488758846143 * (1091354297034504048476160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))) = N3.frac (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913) (1790711811862810695000675210271292517097983827889639843729938316771068979759461848822969342374742876896731350825792313893382862750754596475114448898616197120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1790711811862810695000675210271292517097983827889639843729938316771068979759461848822969342374742876896731350825792313893382862750754596475114448898616197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * (895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 : Int) = (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 1 * 1790711811862810695000675210271292517097983827889639843729938316771068979759461848822969342374742876896731350825792313893382862750754596475114448898616197120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2)))) = N3.frac (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913) (895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G028082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G028082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G028082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((992580950911 : Int) * 549755813888 - (496290475455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992580950910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (496290475455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (992580950910 : Int) = (1 : Int) * 1099511627776 * (496290475455 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) / q11EdgeS004G028082P00LogDown) = N3.frac (1) (992580950910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-581692149168610053516848158718759079092228210397598712298268038250351104962231983560061576017439519472603260340485215848963088521860312 : Int) * 895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 - (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255) * (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) = (-21161074218213283189532186950421739139453150275481745435237502451558045261036603225942446947014994669157737577775982906129912223845149592680800527917500396967 : Int) * 5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 * 895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) = N3.frac (-21161074218213283189532186950421739139453150275481745435237502451558045261036603225942446947014994669157737577775982906129912223845149592680800527917500396967) (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G028082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-21161074218213283189532186950421739139453150275481745435237502451558045261036603225942446947014994669157737577775982906129912223845149592680800527917500396967 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360) * (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Int) = (25325997033179994678250840086356061184707940119776107038758856234815671098100947017254325731492257244985774572930598118833786901639883073559111620034845389706170261730320649 : Int) * 206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogK : Rat) * L2.lo)) = N3.frac (25325997033179994678250840086356061184707940119776107038758856234815671098100947017254325731492257244985774572930598118833786901639883073559111620034845389706170261730320649) (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-581692149168610053516848158718759079092228210397598712298268038250351104962231983560061576017439519472603260340485215848963088521860312 : Int) * 895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 + (29170250792708577659155671326193572087764743906872678511416344724267447298290406510355969853294522023756181764846747826018792867294720494913 : Int) * 5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255) * (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) = (-21161074218213269712876320719058860609532997574051440887925817476380572986685340614381795136847186884699665355706807930773936864647653971998495837756631747161 : Int) * 5685428137282964095133630246769079284393849258644103034802308987093320963956005326341321752694630149166005177546136764053430184065635255 * 895355905931405347500337605135646258548991913944819921864969158385534489879730924411484671187371438448365675412896156946691431375377298237557224449308098560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) = N3.frac (-21161074218213269712876320719058860609532997574051440887925817476380572986685340614381795136847186884699665355706807930773936864647653971998495837756631747161) (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992580950910 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-21161074218213269712876320719058860609532997574051440887925817476380572986685340614381795136847186884699665355706807930773936864647653971998495837756631747161 : Int) * 992580950910 + (1 : Int) * 206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360) * (41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472 : Int) = (-4232214843600979313603081054170741850487498321951830294706135838166388275118652848823713075097330225134088870410936252544074061470966099296243314772336063813 : Int) * 206827214270154635272577986786334285724817132121253401950807875587058467162217843539052959044282802281572471020379012254685720647712155892875718847790170767360 * 992580950910 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) / q11EdgeS004G028082P00LogDown)) = N3.frac (-4232214843600979313603081054170741850487498321951830294706135838166388275118652848823713075097330225134088870410936252544074061470966099296243314772336063813) (41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G028082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4232214843600979313603081054170741850487498321951830294706135838166388275118652848823713075097330225134088870410936252544074061470966099296243314772336063813 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472) * (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Int) = (25325997033199867975172611718370177391598124011005284755315067470335901457115930645813247402964118057226890061346303537227178211237954850970472875237257459950744945653620471 : Int) * 41365442854030927054515597357266857144963426424250680390161575117411693432443568707810591808856560456314494204075802450937144129542431178575143769558034153472 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) / q11EdgeS004G028082P00LogDown)) + ((q11EdgeS004G028082P00LogK : Rat) * L2.hi)) = N3.frac (25325997033199867975172611718370177391598124011005284755315067470335901457115930645813247402964118057226890061346303537227178211237954850970472875237257459950744945653620471) (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411752641362 : Int) * 19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 ≤ (25325997033179994678250840086356061184707940119776107038758856234815671098100947017254325731492257244985774572930598118833786901639883073559111620034845389706170261730320649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18031637102351671737059628203425424751546811149525625328465122689927280063404197633872466780516007973942132278377464657322436367230535432011452880820306826108815116414746624 rfl
  have hInt115 : (25325997033179994678250840086356061184707940119776107038758856234815671098100947017254325731492257244985774572930598118833786901639883073559111620034845389706170261730320649 : Int) * 1099511627776 < ((1411752641362 : Int)+1) * 19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692943115978199943445932365034494770244373478126867380771773404114398094613708892602768113691260004876043134790394635154763248983468692904215496845229173891184883585253375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogK : Rat) * L2.lo))) = N3.frac (1411752641362) 1099511627776 := root129_rdn_cert (1411752641362 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411752641365 : Int)-1) * 19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 < (25325997033199867975172611718370177391598124011005284755315067470335901457115930645813247402964118057226890061346303537227178211237954850970472875237257459950744945653620471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433397713424825625629491114354462829331362490927200480139922720901449158179312708230380439035869278263317393062555609476309427253888445762759841611599979416900336925802495 rfl
  have hInt119 : (25325997033199867975172611718370177391598124011005284755315067470335901457115930645813247402964118057226890061346303537227178211237954850970472875237257459950744945653620471 : Int) * 1099511627776 ≤ (1411752641365 : Int) * 19724580218329871680505560568459919521791184627652492709236896094041678158017906526475234894207267978818175413167859292477199616214004124915668377665536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19291182504905046054876069454105456692459822136725292229096973373140228999838593818244854455171398700554858020105303683000890188960115679152908536053936020583099663074197504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) / q11EdgeS004G028082P00LogDown)) + ((q11EdgeS004G028082P00LogK : Rat) * L2.hi))) = N3.frac (1411752641365) 1099511627776 := root129_rup_cert (1411752641365 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G028082P00LogPositive.lo = N3.frac (705876320681) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G028082P00LogPositive.hi = N3.frac (1411752641365) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411752641362 : Int) * 549755813888 = (705876320681 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogK : Rat) * L2.lo))) = q11EdgeS004G028082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411752641365 : Int) * 1099511627776 = (1411752641365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G028082P00LogY * q11EdgeS004G028082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G028082P00LogY) * q11EdgeS004G028082P00LogP6) / ((1 : Rat) - (q11EdgeS004G028082P00LogY ^ 2))))) + ((q11EdgeS004G028082P00LogUp - q11EdgeS004G028082P00LogDown) / q11EdgeS004G028082P00LogDown)) + ((q11EdgeS004G028082P00LogK : Rat) * L2.hi))) = q11EdgeS004G028082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G028082P00LogValue : QI := ⟨((705876320681 : Rat) / 549755813888), ((1411752641365 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G028082P00LogValue_exact : logI q11EdgeS004G028082P00LogArgument = q11EdgeS004G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G028082P00LogArgument q11EdgeS004G028082P00LogK q11EdgeS004G028082P00LogPositive q11EdgeS004G028082P00LogValue q11EdgeS004G028082P00LogK_exact q11EdgeS004G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00LogArgument = N3.frac (136771143981696645804565791594127891264941841) (37876372454591236829372080539739446025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37876372454591236829372080539739446025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37876372454591236829372080539739446024999999 rfl
  have hInt7 : (0 : Int) * 37876372454591236829372080539739446025000000 < (136771143981696645804565791594127891264941841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136771143981696645804565791594127891264941840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P00LogPositive.lo = N3.frac (705876320681) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G028082P00LogPositive.hi = N3.frac (1411752641365) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G028082P00LogValue.lo = N3.frac (705876320681) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G028082P00LogValue.hi = N3.frac (1411752641365) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (705876320681 : Int) * 549755813888 = (705876320681 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G028082P00LogPositive.lo = q11EdgeS004G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1411752641365 : Int) * 1099511627776 = (1411752641365 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G028082P00LogPositive.hi = q11EdgeS004G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G028082P00AtanMagnitude : Rat := ((10320017797997267160471 : Rat) / 5501670349150000000000)
def q11EdgeS004G028082P00AtanReduced : Rat := ((5501670349150000000000 : Rat) / 10320017797997267160471)
def q11EdgeS004G028082P00AtanRatio : Rat := ((683322900302732839529 : Rat) / 26141705945144534320942)
def q11EdgeS004G028082P00AtanDown : Rat := ((28740338369 : Rat) / 1099511627776)
def q11EdgeS004G028082P00AtanUp : Rat := ((14370169185 : Rat) / 549755813888)
def q11EdgeS004G028082P00AtanIndex : Nat := 2
theorem q11EdgeS004G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G028082P00AtanArgument = q11EdgeS004G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G028082P00AtanArgument = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (0 : Int) * 5501670349150000000000 ≤ (10320017797997267160471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320017797997267160471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G028082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G028082P00AtanMagnitude = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10320017797997267160471 : Int) * 5501670349150000000000 = (10320017797997267160471 : Int) * 5501670349150000000000 := rfl
  have hBridge11 : q11EdgeS004G028082P00AtanArgument = q11EdgeS004G028082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G028082P00AtanMagnitude = q11EdgeS004G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G028082P00AtanMagnitude = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt5 : (1 : Int) * 5501670349150000000000 < (10320017797997267160471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818347448847267160470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5501670349150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5501670349150000000000 * (10320017797997267160471 : Int) = (5501670349150000000000 : Int) * 1 * (10320017797997267160471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G028082P00AtanMagnitude) = N3.frac (5501670349150000000000) (10320017797997267160471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G028082P00AtanReduced = N3.frac (5501670349150000000000) (10320017797997267160471) := rfl
  have hInt14 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5501670349150000000000 : Int) * 10320017797997267160471 = (5501670349150000000000 : Int) * 10320017797997267160471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G028082P00AtanMagnitude) = q11EdgeS004G028082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G028082P00AtanIndex_exact : atIdx q11EdgeS004G028082P00AtanReduced = q11EdgeS004G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G028082P00AtanReduced = N3.frac (5501670349150000000000) (10320017797997267160471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10320017797997267160471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10320017797997267160470 rfl
  have hInt12 : (1 : Int) * 10320017797997267160471 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33693344995202732839529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (10320017797997267160471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10320017797997267160470 rfl
  have hInt24 : (3 : Int) * 10320017797997267160471 ≤ (5501670349150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13053309399208198518587 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G028082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (10320017797997267160471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10320017797997267160470 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (5501670349150000000000 : Int) * 8 < (5 : Int) * 10320017797997267160471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7586726196786335802354 rfl
  have hBridge37 : q11EdgeS004G028082P00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G028082P00AtanIndex]
theorem q11EdgeS004G028082P00AtanRatio_exact : (q11EdgeS004G028082P00AtanReduced - (q11EdgeS004G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G028082P00AtanReduced * ((q11EdgeS004G028082P00AtanIndex : Rat) / 4)) = q11EdgeS004G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G028082P00AtanReduced = N3.frac (5501670349150000000000) (10320017797997267160471) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G028082P00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G028082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G028082P00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20640035595994534320942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5501670349150000000000 : Int) * 2 - (1 : Int) * 10320017797997267160471) * (20640035595994534320942 : Int) = (683322900302732839529 : Int) * 10320017797997267160471 * 2 := rfl
  have hBridge16 : (q11EdgeS004G028082P00AtanReduced - ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (683322900302732839529) (20640035595994534320942) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5501670349150000000000 : Int) * (1 : Int) * (10320017797997267160471 : Int) = (2750835174575000000000 : Int) * 10320017797997267160471 * 2 := rfl
  have hBridge22 : (q11EdgeS004G028082P00AtanReduced * ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2750835174575000000000) (10320017797997267160471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10320017797997267160471 + (2750835174575000000000 : Int) * 1) * (10320017797997267160471 : Int) = (13070852972572267160471 : Int) * 1 * 10320017797997267160471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G028082P00AtanReduced * ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13070852972572267160471) (10320017797997267160471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20640035595994534320942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10320017797997267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26141705945144534320942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13070852972572267160471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (683322900302732839529 : Int) * 10320017797997267160471 * (26141705945144534320942 : Int) = (683322900302732839529 : Int) * 20640035595994534320942 * (13070852972572267160471 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P00AtanReduced - ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P00AtanReduced * ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (683322900302732839529) (26141705945144534320942) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G028082P00AtanRatio = N3.frac (683322900302732839529) (26141705945144534320942) := rfl
  have hInt35 : (26141705945144534320942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (26141705945144534320942 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (683322900302732839529 : Int) * 26141705945144534320942 = (683322900302732839529 : Int) * 26141705945144534320942 := rfl
  have hBridge38 : ((q11EdgeS004G028082P00AtanReduced - ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G028082P00AtanReduced * ((q11EdgeS004G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G028082P00AtanDown_exact : rdn q11EdgeS004G028082P00AtanRatio = q11EdgeS004G028082P00AtanDown := by
  have hBridge1 : q11EdgeS004G028082P00AtanRatio = N3.frac (683322900302732839529) (26141705945144534320942) := rfl
  have hInt2 : 0 < (26141705945144534320942 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28740338369 : Int) * 26141705945144534320942 ≤ (683322900302732839529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2122278576974664333906 rfl
  have hInt4 : (683322900302732839529 : Int) * 1099511627776 < ((28740338369 : Int)+1) * 26141705945144534320942 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24019427368169869987035 rfl
  have hBridge5 : (rdn q11EdgeS004G028082P00AtanRatio) = N3.frac (28740338369) 1099511627776 := root129_rdn_cert (28740338369 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28740338369 : Int) * 1099511627776 = (28740338369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G028082P00AtanRatio) = q11EdgeS004G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G028082P00AtanUp_exact : rup q11EdgeS004G028082P00AtanRatio = q11EdgeS004G028082P00AtanUp := by
  have hBridge1 : q11EdgeS004G028082P00AtanRatio = N3.frac (683322900302732839529) (26141705945144534320942) := rfl
  have hInt2 : 0 < (26141705945144534320942 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28740338370 : Int)-1) * 26141705945144534320942 < (683322900302732839529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2122278576974664333905 rfl
  have hInt4 : (683322900302732839529 : Int) * 1099511627776 ≤ (28740338370 : Int) * 26141705945144534320942 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24019427368169869987036 rfl
  have hBridge5 : (rup q11EdgeS004G028082P00AtanRatio) = N3.frac (28740338370) 1099511627776 := root129_rup_cert (28740338370 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G028082P00AtanUp = N3.frac (14370169185) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28740338370 : Int) * 549755813888 = (14370169185 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G028082P00AtanRatio) = q11EdgeS004G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G028082P00AtanH0 : Rat := ((8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G028082P00AtanH1 : Rat := ((2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G028082P00AtanH2 : Rat := ((1223827764001011909166495271567758512750352284350749730634357886277654765893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G028082P00AtanH3 : Rat := ((144611814323677100638290292308735931134123578643775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G028082P00AtanH4 : Rat := ((13290749952314839399546487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G028082P00AtanP1 : Rat := ((826007049564613580161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G028082P00AtanP2 : Rat := ((682287645930437995667013604680221972785921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G028082P00AtanP3 : Rat := ((563574405369386818546790032941140296955450987559966167025713281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G028082P00AtanP4 : Rat := ((465516431789298723630048696821308883176404102348347234575346105599338249530095818241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G028082P00AtanP5 : Rat := ((384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G028082P00AtanP6 : Rat := ((317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G028082P00AtanH6_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 6 0 = q11EdgeS004G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G028082P00AtanH5_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 5 1 = q11EdgeS004G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-826007049564613580161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH6)) = q11EdgeS004G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 5 0 q11EdgeS004G028082P00AtanH6 q11EdgeS004G028082P00AtanH5 q11EdgeS004G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63c9239213c4c166 : q11EdgeS004G028082P00AtanH4 = N3.frac (13290749952314839399546487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanH4_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 4 2 = q11EdgeS004G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH4 = N3.frac (13290749952314839399546487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63c9239213c4c166
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-826007049564613580161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-826007049564613580161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH5) = N3.frac (-826007049564613580161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-826007049564613580161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290749952314839399546487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH5)) = N3.frac (13290749952314839399546487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290749952314839399546487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290749952314839399546487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH5)) = q11EdgeS004G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 4 1 q11EdgeS004G028082P00AtanH5 q11EdgeS004G028082P00AtanH4 q11EdgeS004G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dafa4b1548ab2148 : q11EdgeS004G028082P00AtanH3 = N3.frac (144611814323677100638290292308735931134123578643775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanH3_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 3 3 = q11EdgeS004G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH3 = N3.frac (144611814323677100638290292308735931134123578643775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dafa4b1548ab2148
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH4 = N3.frac (13290749952314839399546487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63c9239213c4c166
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-826007049564613580161 : Int) * (13290749952314839399546487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10978253154612609124929447168012544544820444407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH4) = N3.frac (-10978253154612609124929447168012544544820444407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10978253154612609124929447168012544544820444407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144611814323677100638290292308735931134123578643775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH4)) = N3.frac (144611814323677100638290292308735931134123578643775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144611814323677100638290292308735931134123578643775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144611814323677100638290292308735931134123578643775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH4)) = q11EdgeS004G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 3 2 q11EdgeS004G028082P00AtanH4 q11EdgeS004G028082P00AtanH3 q11EdgeS004G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62584a342fbbd233 : q11EdgeS004G028082P00AtanH2 = N3.frac (1223827764001011909166495271567758512750352284350749730634357886277654765893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanH2_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 2 4 = q11EdgeS004G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH2 = N3.frac (1223827764001011909166495271567758512750352284350749730634357886277654765893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62584a342fbbd233
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH3 = N3.frac (144611814323677100638290292308735931134123578643775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dafa4b1548ab2148
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-826007049564613580161 : Int) * (144611814323677100638290292308735931134123578643775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-119450378081686246945979289416803743618811236810841468783042243626147775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH3) = N3.frac (-119450378081686246945979289416803743618811236810841468783042243626147775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-119450378081686246945979289416803743618811236810841468783042243626147775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223827764001011909166495271567758512750352284350749730634357886277654765893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH3)) = N3.frac (1223827764001011909166495271567758512750352284350749730634357886277654765893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223827764001011909166495271567758512750352284350749730634357886277654765893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223827764001011909166495271567758512750352284350749730634357886277654765893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH3)) = q11EdgeS004G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 2 3 q11EdgeS004G028082P00AtanH3 q11EdgeS004G028082P00AtanH2 q11EdgeS004G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_193e7d319121241d : q11EdgeS004G028082P00AtanH1 = N3.frac (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanH1_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 1 5 = q11EdgeS004G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH1 = N3.frac (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_193e7d319121241d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH2 = N3.frac (1223827764001011909166495271567758512750352284350749730634357886277654765893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62584a342fbbd233
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-826007049564613580161 : Int) * (1223827764001011909166495271567758512750352284350749730634357886277654765893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1010890360517734055437515536601430441370297449288832836020092354532054391620653930822611044248773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH2) = N3.frac (-1010890360517734055437515536601430441370297449288832836020092354532054391620653930822611044248773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1010890360517734055437515536601430441370297449288832836020092354532054391620653930822611044248773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH2)) = N3.frac (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH2)) = q11EdgeS004G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 1 4 q11EdgeS004G028082P00AtanH2 q11EdgeS004G028082P00AtanH1 q11EdgeS004G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6992bbfbf3e3c817 : q11EdgeS004G028082P00AtanH0 = N3.frac (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanH0_exact : hsum (-q11EdgeS004G028082P00AtanDown ^ 2) 0 6 = q11EdgeS004G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge8 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (-826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G028082P00AtanH0 = N3.frac (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6992bbfbf3e3c817
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G028082P00AtanH1 = N3.frac (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_193e7d319121241d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-826007049564613580161 : Int) * (2466054136128133411110812555089231261924753425872645116452812964680131728885019181345698599367496507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2036978101049811419460093550502922978967730540970322798034553469539812331114948371922617645605731248251403255952931997627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH1) = N3.frac (-2036978101049811419460093550502922978967730540970322798034553469539812331114948371922617645605731248251403255952931997627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2036978101049811419460093550502922978967730540970322798034553469539812331114948371922617645605731248251403255952931997627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH1)) = N3.frac (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G028082P00AtanDown ^ 2)) * q11EdgeS004G028082P00AtanH1)) = q11EdgeS004G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G028082P00AtanDown ^ 2) 0 5 q11EdgeS004G028082P00AtanH1 q11EdgeS004G028082P00AtanH0 q11EdgeS004G028082P00AtanH1_exact hBridge33
theorem q11EdgeS004G028082P00AtanP0_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6eb003386c794026 : q11EdgeS004G028082P00AtanP1 = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP1_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP1 = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb003386c794026
  have hBridge2 : q11EdgeS004G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP0 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (826007049564613580161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (826007049564613580161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP0 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 0 q11EdgeS004G028082P00AtanP0 q11EdgeS004G028082P00AtanP1 q11EdgeS004G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a9a0992154f0bb0 : q11EdgeS004G028082P00AtanP2 = N3.frac (682287645930437995667013604680221972785921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP2_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP2 = N3.frac (682287645930437995667013604680221972785921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9a0992154f0bb0
  have hBridge2 : q11EdgeS004G028082P00AtanP1 = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6eb003386c794026
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (826007049564613580161 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (682287645930437995667013604680221972785921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP1 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (682287645930437995667013604680221972785921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (682287645930437995667013604680221972785921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (682287645930437995667013604680221972785921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP1 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 1 q11EdgeS004G028082P00AtanP1 q11EdgeS004G028082P00AtanP2 q11EdgeS004G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8582476c63ed7a97 : q11EdgeS004G028082P00AtanP3 = N3.frac (563574405369386818546790032941140296955450987559966167025713281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP3_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP3 = N3.frac (563574405369386818546790032941140296955450987559966167025713281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8582476c63ed7a97
  have hBridge2 : q11EdgeS004G028082P00AtanP2 = N3.frac (682287645930437995667013604680221972785921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a9a0992154f0bb0
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (682287645930437995667013604680221972785921 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (563574405369386818546790032941140296955450987559966167025713281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP2 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (563574405369386818546790032941140296955450987559966167025713281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (563574405369386818546790032941140296955450987559966167025713281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (563574405369386818546790032941140296955450987559966167025713281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP2 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 2 q11EdgeS004G028082P00AtanP2 q11EdgeS004G028082P00AtanP3 q11EdgeS004G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_053d634b0ea170c2 : q11EdgeS004G028082P00AtanP4 = N3.frac (465516431789298723630048696821308883176404102348347234575346105599338249530095818241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP4_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP4 = N3.frac (465516431789298723630048696821308883176404102348347234575346105599338249530095818241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_053d634b0ea170c2
  have hBridge2 : q11EdgeS004G028082P00AtanP3 = N3.frac (563574405369386818546790032941140296955450987559966167025713281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8582476c63ed7a97
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (563574405369386818546790032941140296955450987559966167025713281 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (465516431789298723630048696821308883176404102348347234575346105599338249530095818241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP3 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (465516431789298723630048696821308883176404102348347234575346105599338249530095818241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (465516431789298723630048696821308883176404102348347234575346105599338249530095818241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (465516431789298723630048696821308883176404102348347234575346105599338249530095818241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP3 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 3 q11EdgeS004G028082P00AtanP3 q11EdgeS004G028082P00AtanP4 q11EdgeS004G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8233521302a95bb5 : q11EdgeS004G028082P00AtanP5 = N3.frac (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP5_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP5 = N3.frac (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8233521302a95bb5
  have hBridge2 : q11EdgeS004G028082P00AtanP4 = N3.frac (465516431789298723630048696821308883176404102348347234575346105599338249530095818241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_053d634b0ea170c2
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (465516431789298723630048696821308883176404102348347234575346105599338249530095818241 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP4 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP4 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 4 q11EdgeS004G028082P00AtanP4 q11EdgeS004G028082P00AtanP5 q11EdgeS004G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b90e43ba43feed57 : q11EdgeS004G028082P00AtanP6 = N3.frac (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanP6_exact : (q11EdgeS004G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G028082P00AtanP6 = N3.frac (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b90e43ba43feed57
  have hBridge2 : q11EdgeS004G028082P00AtanP5 = N3.frac (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8233521302a95bb5
  have hBridge3 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28740338369 : Int) * (28740338369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (826007049564613580161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G028082P00AtanDown ^ 2) = (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanDown) := pow_two q11EdgeS004G028082P00AtanDown
  have hBridge10 : (q11EdgeS004G028082P00AtanDown ^ 2) = N3.frac (826007049564613580161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (384519854346125327661452995343934515701078968016514291203880204514521613035311221212102956663425739516801 : Int) * (826007049564613580161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G028082P00AtanP5 * (q11EdgeS004G028082P00AtanDown ^ 2)) = N3.frac (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G028082P00AtanP5 * (q11EdgeS004G028082P00AtanDown ^ 2)) = q11EdgeS004G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G028082P00AtanDown ^ 2) 5 q11EdgeS004G028082P00AtanP5 q11EdgeS004G028082P00AtanP6 q11EdgeS004G028082P00AtanP5_exact hBridge19
def q11EdgeS004G028082P00AtanSeries : QI := ⟨((4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751 : Rat) / (45045 * 2 ^ 520)), ((4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G028082P00AtanShifted : QI := ⟨((7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G028082P00AtanPositive : QI := ⟨((3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G028082P00AtanValue : QI := ⟨((1188589093519 : Rat) / 1099511627776), ((1188589093521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bb07da7bf8972165 : q11EdgeS004G028082P00AtanSeries.lo = N3.frac (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_967ca90b5eafd747 : q11EdgeS004G028082P00AtanSeries.hi = N3.frac (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanSeries_exact : atser q11EdgeS004G028082P00AtanRatio = q11EdgeS004G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G028082P00AtanRatio q11EdgeS004G028082P00AtanDown q11EdgeS004G028082P00AtanUp q11EdgeS004G028082P00AtanH0 q11EdgeS004G028082P00AtanP6 q11EdgeS004G028082P00AtanSeries
    q11EdgeS004G028082P00AtanDown_exact q11EdgeS004G028082P00AtanUp_exact q11EdgeS004G028082P00AtanH0_exact q11EdgeS004G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00AtanDown = N3.frac (28740338369) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G028082P00AtanUp = N3.frac (14370169185) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G028082P00AtanH0 = N3.frac (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6992bbfbf3e3c817
  have hBridge7 : q11EdgeS004G028082P00AtanP6 = N3.frac (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b90e43ba43feed57
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28740338369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28740338369 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G028082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (28740338369 : Int) * (8945458849470088451738299837439933221573462841612289149160200116943804197957239791019798531470071854677153087629617132550213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (257095514199735778447318063564801375500785572658985443655531263548718302807373730187179857372659160100164774992088304535412645503022597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) = N3.frac (257095514199735778447318063564801375500785572658985443655531263548718302807373730187179857372659160100164774992088304535412645503022597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28740338369 : Int) * (317616110387457938091146936665586270819848534933212215966027092009000588275918277480075081039153677634385717805789026819784961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) = N3.frac (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat)) = N3.frac (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((257095514199735778447318063564801375500785572658985443655531263548718302807373730187179857372659160100164774992088304535412645503022597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) - ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat))) = N3.frac (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((257095514199735778447318063564801375500785572658985443655531263548718302807373730187179857372659160100164774992088304535412645503022597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9128394483981196834494616923066762021123317935309435902947922832959772900569945628968990484590372832602992999199324857827835762957468609 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4040522267901081420363141092109276479940548778852985175009607096411163297650915572841734244237649226315391271685108422397607948176466063108491707345083353698121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) + ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat))) = N3.frac (4040522267901081420363141092109276479940548778852985175009607096411163297650915572841734244237649226315391271685108422397607948176466063108491707345083353698121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14370169185 : Int) * 1099511627776 - (28740338369 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G028082P00AtanUp - q11EdgeS004G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4040522267901081420363141092109276479940548778852985175009607096411163297650915572841734244237649226315391271685108422397607948176466063108491707345083353698121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) + ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P00AtanUp - q11EdgeS004G028082P00AtanDown)) = N3.frac (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G028082P00AtanSeries.lo = N3.frac (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb07da7bf8972165
  have hBridge52 : q11EdgeS004G028082P00AtanSeries.hi = N3.frac (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967ca90b5eafd747
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) - ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat))) = q11EdgeS004G028082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanH0) + ((q11EdgeS004G028082P00AtanDown * q11EdgeS004G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G028082P00AtanUp - q11EdgeS004G028082P00AtanDown)) = q11EdgeS004G028082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6724dac735eec26c : q11EdgeS004G028082P00AtanShifted.lo = N3.frac (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6ae29a28e17c3b1 : q11EdgeS004G028082P00AtanShifted.hi = N3.frac (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanShifted_exact : atanS q11EdgeS004G028082P00AtanReduced = q11EdgeS004G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G028082P00AtanReduced q11EdgeS004G028082P00AtanRatio q11EdgeS004G028082P00AtanIndex q11EdgeS004G028082P00AtanSeries q11EdgeS004G028082P00AtanShifted
    q11EdgeS004G028082P00AtanIndex_exact q11EdgeS004G028082P00AtanRatio_exact q11EdgeS004G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G028082P00AtanSeries.lo = N3.frac (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb07da7bf8972165
  have hBridge9 : q11EdgeS004G028082P00AtanSeries.hi = N3.frac (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967ca90b5eafd747
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4040522267901081420299881318335286785877501083576132514203222503119468906843486467609323018036699503106636167626897138667669206692014741843744805507788096237751 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G028082P00AtanSeries.lo) = N3.frac (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4040522268041700583812124962171860527156581955095430778345950721901614022897240442816870586595968414727886267526002826509971709504791517172965248156705194676041 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G028082P00AtanSeries.hi) = N3.frac (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G028082P00AtanShifted.lo = N3.frac (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6724dac735eec26c
  have hBridge21 : q11EdgeS004G028082P00AtanShifted.hi = N3.frac (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ae29a28e17c3b1
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G028082P00AtanSeries.lo) = q11EdgeS004G028082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G028082P00AtanSeries.hi) = q11EdgeS004G028082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G028082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_51cd607c14e18362 : q11EdgeS004G028082P00AtanPositive.lo = N3.frac (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_16edd0b6a310c916 : q11EdgeS004G028082P00AtanPositive.hi = N3.frac (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G028082P00AtanPositive_exact : atanP q11EdgeS004G028082P00AtanMagnitude = q11EdgeS004G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G028082P00AtanMagnitude q11EdgeS004G028082P00AtanReduced q11EdgeS004G028082P00AtanShifted q11EdgeS004G028082P00AtanPositive
    q11EdgeS004G028082P00AtanReduced_exact q11EdgeS004G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00AtanMagnitude = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (1 : Int) * 5501670349150000000000 < (10320017797997267160471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818347448847267160470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G028082P00AtanShifted.lo = N3.frac (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6724dac735eec26c
  have hBridge24 : q11EdgeS004G028082P00AtanShifted.hi = N3.frac (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6ae29a28e17c3b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1444362531802854348434270697904562790882009279071943643040523014071978721032103539904865467230621016473804093763562362420161495191354573365371364176215310794634934605570407781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P00AtanShifted.hi) = N3.frac (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7221812659000861253692992736545741677475922332605410569130353348240598226271735124063220657676071217388782465143695362930048402796020436582948747205573708538169609155306163463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P00AtanShifted.lo) = N3.frac (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G028082P00AtanPositive.lo = N3.frac (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51cd607c14e18362
  have hBridge46 : q11EdgeS004G028082P00AtanPositive.hi = N3.frac (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16edd0b6a310c916
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G028082P00AtanShifted.hi) = q11EdgeS004G028082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G028082P00AtanShifted.lo) = q11EdgeS004G028082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G028082P00AtanValue_exact : atanI q11EdgeS004G028082P00AtanArgument = q11EdgeS004G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G028082P00AtanArgument q11EdgeS004G028082P00AtanMagnitude q11EdgeS004G028082P00AtanPositive q11EdgeS004G028082P00AtanValue
    q11EdgeS004G028082P00AtanMagnitude_exact q11EdgeS004G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00AtanArgument = N3.frac (10320017797997267160471) (5501670349150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5501670349150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5501670349149999999999 rfl
  have hInt7 : (0 : Int) * 5501670349150000000000 ≤ (10320017797997267160471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320017797997267160471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G028082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G028082P00AtanPositive.lo = N3.frac (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51cd607c14e18362
  have hBridge10 : q11EdgeS004G028082P00AtanPositive.hi = N3.frac (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_16edd0b6a310c916
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1188589093519 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 180659282843469847398351846221180382918894405404749427655025968713184487096366140313397081057292761171614053574342124584193604856153621609795677307585114554081172486331826176 rfl
  have hInt13 : (3187912063889245037560323027668516900503877283714441668537033451262544709804836790616855722309356453823531271436008256461884347900591845716049390219507678034062049340858794651 : Int) * 1099511627776 < ((1188589093519 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2768338315810164363296530751650803693313078413875447641190471224804622450084605166180940945119114294005619760156176743388010221566034528991947993197683723845918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G028082P00AtanPositive.lo) = N3.frac (1188589093519) 1099511627776 := root129_rdn_cert (1188589093519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1188589093521 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 903296518124331791570435885867671324639802952532343480895024271346297269084021528302333238510993103816252329664865163354706274927052687488825125370285396605000089241839992831 rfl
  have hInt17 : (15939560319459635676353700831285997634720882546273315590663228298914023854634103958383330463453340416760252811508567907859611658006974630523460120433595939370358902339471569657 : Int) * 1099511627776 ≤ (1188589093521 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13841691475143839261903977103492249056520061143868641863332461696242737416820835004169356892371042172069916738987729176506312857183888065519893227156058795394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G028082P00AtanPositive.hi) = N3.frac (1188589093521) 1099511627776 := root129_rup_cert (1188589093521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G028082P00AtanValue.lo = N3.frac (1188589093519) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G028082P00AtanValue.hi = N3.frac (1188589093521) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1188589093519 : Int) * 1099511627776 = (1188589093519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G028082P00AtanPositive.lo) = q11EdgeS004G028082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1188589093521 : Int) * 1099511627776 = (1188589093521 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G028082P00AtanPositive.hi) = q11EdgeS004G028082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G028082P00 : EV := ⟨⟨((402461771259 : Rat) / 1099511627776), ((786058147 : Rat) / 2147483648)⟩, ⟨((705876320681 : Rat) / 1099511627776), ((1411752641365 : Rat) / 2199023255552)⟩, ⟨((1188589093519 : Rat) / 1099511627776), ((1188589093521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G028082P00AtU_exact : edge q11EdgeS004G028082P00U q11EdgeS004G028082Y = q11EdgeS004G028082P00 := by
  refine q11Edge082_exact q11EdgeS004G028082P00U q11EdgeS004G028082Y q11EdgeS004G028082P00LogArgument q11EdgeS004G028082P00AtanArgument q11EdgeS004G028082P00LogValue q11EdgeS004G028082P00AtanValue q11EdgeS004G028082P00
    q11EdgeS004G028082P00LogArgument_exact q11EdgeS004G028082P00AtanArgument_exact q11EdgeS004G028082P00LogValue_exact q11EdgeS004G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G028082P00U = N3.frac (10320017797997267160471) (6154378315848907645000) := rfl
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
  have hInt18 : (0 : Int) * 6154378315848907645000 ≤ (10320017797997267160471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320017797997267160471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G028082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1230875663169781529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230875663169781528 rfl
  have hInt22 : (0 : Int) * 1230875663169781529 ≤ (1100334069830000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100334069830000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G028082P00LogValue.lo = N3.frac (705876320681) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G028082P00LogValue.hi = N3.frac (1411752641365) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (705876320681 : Int) * (1099511627776 : Int) = (705876320681 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) = N3.frac (705876320681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1411752641365 : Int) * (2199023255552 : Int) = (1411752641365 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) = N3.frac (1411752641365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G028082P00AtanValue.lo = N3.frac (1188589093519) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G028082P00AtanValue.hi = N3.frac (1188589093521) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((705876320681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-393635307095 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-393635307095) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10320017797997267160471 : Int) * (-393635307095 : Int) * (1353362104001669980805088149504000 : Int) = (-812464675028103986936552145968349 : Int) * 6154378315848907645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (-812464675028103986936552145968349) (1353362104001669980805088149504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1100334069830000000 : Int) * (1188589093519 : Int) * (10573141437513046725039751168 : Int) = (10217539645525873018998203125 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.lo) = N3.frac (10217539645525873018998203125) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1353362104001669980805088149504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-812464675028103986936552145968349 : Int) * 10573141437513046725039751168 + (10217539645525873018998203125 : Int) * 1353362104001669980805088149504000) * (1353362104001669980805088149504000 : Int) = (495380399599207759495217854031651 : Int) * 1353362104001669980805088149504000 * 10573141437513046725039751168 := rfl
  have hBridge57 : ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.lo)) = N3.frac (495380399599207759495217854031651) (1353362104001669980805088149504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1411752641365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787270614187 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-787270614187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6154378315848907645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10320017797997267160471 : Int) * (-787270614187 : Int) * (13533621040016699808050881495040000 : Int) = (-8124646750250079815971529658202077 : Int) * 6154378315848907645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (-8124646750250079815971529658202077) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1230875663169781529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1100334069830000000 : Int) * (1188589093521 : Int) * (10573141437513046725039751168 : Int) = (10217539645543065738839296875 : Int) * 1230875663169781529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.hi) = N3.frac (10217539645543065738839296875) (10573141437513046725039751168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10573141437513046725039751168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13533621040016699808050881495040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8124646750250079815971529658202077 : Int) * 10573141437513046725039751168 + (10217539645543065738839296875 : Int) * 13533621040016699808050881495040000) * (13533621040016699808050881495040000 : Int) = (4953803996045044329742770341797923 : Int) * 13533621040016699808050881495040000 * 10573141437513046725039751168 := rfl
  have hBridge77 : ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.hi)) = N3.frac (4953803996045044329742770341797923) (13533621040016699808050881495040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1353362104001669980805088149504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (402461771259 : Int) * 1353362104001669980805088149504000 ≤ (495380399599207759495217854031651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331189273812595285067712929202176 rfl
  have hInt80 : (495380399599207759495217854031651 : Int) * 1099511627776 < ((402461771259 : Int)+1) * 1353362104001669980805088149504000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022172830189074695737375220301823 rfl
  have hBridge81 : (rdn ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.lo))) = N3.frac (402461771259) 1099511627776 := root129_rdn_cert (402461771259 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13533621040016699808050881495040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((402461771264 : Int)-1) * 13533621040016699808050881495040000 < (4953803996045044329742770341797923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7414949365642435755662259150389247 rfl
  have hInt84 : (4953803996045044329742770341797923 : Int) * 1099511627776 ≤ (402461771264 : Int) * 13533621040016699808050881495040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6118671674374264052388622344650752 rfl
  have hBridge85 : (rup ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.hi))) = N3.frac (402461771264) 1099511627776 := root129_rup_cert (402461771264 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G028082P00.g.lo = N3.frac (402461771259) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (402461771259 : Int) * 1099511627776 = (402461771259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.lo))) = q11EdgeS004G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G028082P00.g.hi = N3.frac (786058147) (2147483648) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402461771264 : Int) * 2147483648 = (786058147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G028082Y * q11EdgeS004G028082P00AtanValue.hi))) = q11EdgeS004G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G028082P00.l.lo = N3.frac (705876320681) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (705876320681 : Int) * 1099511627776 = (705876320681 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.lo) = q11EdgeS004G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G028082P00.l.hi = N3.frac (1411752641365) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1411752641365 : Int) * 2199023255552 = (1411752641365 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G028082P00LogValue.hi) = q11EdgeS004G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G028082P00.a.lo = N3.frac (1188589093519) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1188589093519 : Int) * 1099511627776 = (1188589093519 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G028082P00AtanValue.lo = q11EdgeS004G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G028082P00.a.hi = N3.frac (1188589093521) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1188589093521 : Int) * 1099511627776 = (1188589093521 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G028082P00AtanValue.hi = q11EdgeS004G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G028082P00_exact : edge (q11EdgeS004G028082X - pinnedEdge 0) q11EdgeS004G028082Y = q11EdgeS004G028082P00 := by
  rw [q11EdgeS004G028082P00U_exact]
  exact q11EdgeS004G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
