/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G010.Coordinates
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
def q11EdgeS003G010082P04U : Rat := ((514449740794623151459 : Rat) / 316027281943320205000)
def q11EdgeS003G010082P04LogArgument : Rat := ((270438979315831662663708544154632853828681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082P04AtanArgument : Rat := ((514449740794623151459 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082P04U_exact : q11EdgeS003G010082X - pinnedEdge 4 = q11EdgeS003G010082P04U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (24 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (514449740794623151459 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 4) = N3.frac (514449740794623151459) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P04U = N3.frac (514449740794623151459) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (514449740794623151459 : Int) * 316027281943320205000 = (514449740794623151459 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 4) = q11EdgeS003G010082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P04LogArgument_exact : q11EdgeS003G010082P04U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P04LogArgument := by
  have hBridge1 : q11EdgeS003G010082P04U = N3.frac (514449740794623151459) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (514449740794623151459 : Int) * (514449740794623151459 : Int) * (99873242932482800886878219161242025000000 : Int) = (264658535803654947963552294154632853828681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082P04U * q11EdgeS003G010082P04U) = N3.frac (264658535803654947963552294154632853828681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04U ^ 2) = (q11EdgeS003G010082P04U * q11EdgeS003G010082P04U) := pow_two q11EdgeS003G010082P04U
  have hBridge8 : (q11EdgeS003G010082P04U ^ 2) = N3.frac (264658535803654947963552294154632853828681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((264658535803654947963552294154632853828681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P04U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P04LogArgument = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 = (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P04U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P04AtanArgument_exact : q11EdgeS003G010082P04U / q11EdgeS003G010082Y = q11EdgeS003G010082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P04U = N3.frac (514449740794623151459) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (514449740794623151459 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (514449740794623151459 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P04U / q11EdgeS003G010082Y) = N3.frac (514449740794623151459) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P04AtanArgument = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (514449740794623151459 : Int) * 76029228012500000000 = (514449740794623151459 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P04U / q11EdgeS003G010082Y) = q11EdgeS003G010082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P04LogK : Int := 2
def q11EdgeS003G010082P04LogDown : Rat := ((744320484723 : Rat) / 1099511627776)
def q11EdgeS003G010082P04LogUp : Rat := ((186080121181 : Rat) / 274877906944)
def q11EdgeS003G010082P04LogY : Rat := ((-355191143053 : Rat) / 1843832112499)
theorem q11EdgeS003G010082P04LogK_exact : logRed q11EdgeS003G010082P04LogArgument = q11EdgeS003G010082P04LogK := by
  have hBridge1 : q11EdgeS003G010082P04LogArgument = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (31689965820623446543534084555698455641721 : Int) * 270438979315831662663708544154632853828681 + (-85810791353563044983440659440310837533106 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P04LogArgument.num = (270438979315831662663708544154632853828681 : Int) ∧ q11EdgeS003G010082P04LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (31689965820623446543534084555698455641721) (-85810791353563044983440659440310837533106) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 270438979315831662663708544154632853828681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (270438979315831662663708544154632853828681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 270438979315831662663708544154632853828681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (199746485864965601773756438322484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270438979315831662663708544154632853828681 : Int) * 1 * (199746485864965601773756438322484050000000 : Int) = (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P04LogArgument / pow2z (1 : Int)) = N3.frac (270438979315831662663708544154632853828681) (199746485864965601773756438322484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (199746485864965601773756438322484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199746485864965601773756438322484049999999 rfl
  have hInt41 : (4 : Int) * 199746485864965601773756438322484050000000 < (270438979315831662663708544154632853828681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12330994487632580896099879173962361486042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G010082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 270438979315831662663708544154632853828681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G010082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G010082P04LogDown_exact : rdn (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK) = q11EdgeS003G010082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogArgument = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270438979315831662663708544154632853828681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK) = N3.frac (270438979315831662663708544154632853828681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (744320484723 : Int) * 399492971729931203547512876644968100000000 ≤ (270438979315831662663708544154632853828681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175936950647143958832776793948983845043456 rfl
  have hInt18 : (270438979315831662663708544154632853828681 : Int) * 1099511627776 < ((744320484723 : Int)+1) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223556021082787244714736082695984254956543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK)) = N3.frac (744320484723) 1099511627776 := root129_rdn_cert (744320484723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P04LogDown = N3.frac (744320484723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (744320484723 : Int) * 1099511627776 = (744320484723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK)) = q11EdgeS003G010082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P04LogUp_exact : rup (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK) = q11EdgeS003G010082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogArgument = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (270438979315831662663708544154632853828681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (270438979315831662663708544154632853828681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK) = N3.frac (270438979315831662663708544154632853828681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((744320484724 : Int)-1) * 399492971729931203547512876644968100000000 < (270438979315831662663708544154632853828681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175936950647143958832776793948983845043455 rfl
  have hInt18 : (270438979315831662663708544154632853828681 : Int) * 1099511627776 ≤ (744320484724 : Int) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 223556021082787244714736082695984254956544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK)) = N3.frac (744320484724) 1099511627776 := root129_rup_cert (744320484724 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P04LogUp = N3.frac (186080121181) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (744320484724 : Int) * 274877906944 = (186080121181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P04LogArgument / pow2z q11EdgeS003G010082P04LogK)) = q11EdgeS003G010082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P04LogY_exact : logCoordinate q11EdgeS003G010082P04LogDown = q11EdgeS003G010082P04LogY := by
  have hBridge1 : q11EdgeS003G010082P04LogDown = N3.frac (744320484723) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((744320484723 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-355191143053 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P04LogDown - (1 : Rat)) = N3.frac (-355191143053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((744320484723 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1843832112499 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P04LogDown + (1 : Rat)) = N3.frac (1843832112499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-355191143053 : Int) * 1099511627776 * (1843832112499 : Int) = (-355191143053 : Int) * 1099511627776 * (1843832112499 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P04LogDown - (1 : Rat)) / (q11EdgeS003G010082P04LogDown + (1 : Rat))) = N3.frac (-355191143053) (1843832112499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P04LogDown = ((q11EdgeS003G010082P04LogDown - (1 : Rat)) / (q11EdgeS003G010082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P04LogDown = N3.frac (-355191143053) (1843832112499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt23 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-355191143053 : Int) * 1843832112499 = (-355191143053 : Int) * 1843832112499 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P04LogDown = q11EdgeS003G010082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P04LogH0 : Rat := ((1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468 : Rat) / 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465)
def q11EdgeS003G010082P04LogH1 : Rat := ((157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267 : Rat) / 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465)
def q11EdgeS003G010082P04LogH2 : Rat := ((27974130114673527389762505870961613955495100003201663438609276707819824591968 : Rat) / 136154338865209023896540867943010154351791839554305769528319646866413974878465)
def q11EdgeS003G010082P04LogH3 : Rat := ((1178278272451525516420229891392198507200149482329695 : Rat) / 8009745782297454722390983307975864023704872071650693)
def q11EdgeS003G010082P04LogH4 : Rat := ((38532332182837445303722292 : Rat) / 336571969049169974210475099)
def q11EdgeS003G010082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P04LogP1 : Rat := ((126160748103296710160809 : Rat) / 3399716859082524992025001)
def q11EdgeS003G010082P04LogP2 : Rat := ((15916534361983484450323937780310181302639534481 : Rat) / 11558074721929949094359283272692444478650609050001)
def q11EdgeS003G010082P04LogP3 : Rat := ((2008041882319664798653601824940215503079504663074829960915018410355129 : Rat) / 39294181490680814977356671845024575570502695398068043153916204001851075001)
def q11EdgeS003G010082P04LogP4 : Rat := ((253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361 : Rat) / 133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001)
def q11EdgeS003G010082P04LogP5 : Rat := ((31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049 : Rat) / 454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001)
def q11EdgeS003G010082P04LogP6 : Rat := ((4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641 : Rat) / 1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001)
theorem q11EdgeS003G010082P04LogH6_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 6 0 = q11EdgeS003G010082P04LogH6 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P04LogH5_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 5 1 = q11EdgeS003G010082P04LogH5 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3399716859082524992025001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH6)) = q11EdgeS003G010082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 5 0 q11EdgeS003G010082P04LogH6 q11EdgeS003G010082P04LogH5 q11EdgeS003G010082P04LogH6_exact hBridge32
theorem q11EdgeS003G010082P04LogH4_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 4 2 = q11EdgeS003G010082P04LogH4 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH4 = N3.frac (38532332182837445303722292) (336571969049169974210475099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37396885449907774912275011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (1 : Int) * (37396885449907774912275011 : Int) = (126160748103296710160809 : Int) * 3399716859082524992025001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH5) = N3.frac (126160748103296710160809) (37396885449907774912275011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37396885449907774912275011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336571969049169974210475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37396885449907774912275011 + (126160748103296710160809 : Int) * 9) * (336571969049169974210475099 : Int) = (38532332182837445303722292 : Int) * 9 * 37396885449907774912275011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH5)) = N3.frac (38532332182837445303722292) (336571969049169974210475099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336571969049169974210475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336571969049169974210475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38532332182837445303722292 : Int) * 336571969049169974210475099 = (38532332182837445303722292 : Int) * 336571969049169974210475099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH5)) = q11EdgeS003G010082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 4 1 q11EdgeS003G010082P04LogH5 q11EdgeS003G010082P04LogH4 q11EdgeS003G010082P04LogH5_exact hBridge32
theorem q11EdgeS003G010082P04LogH3_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 3 3 = q11EdgeS003G010082P04LogH3 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH3 = N3.frac (1178278272451525516420229891392198507200149482329695) (8009745782297454722390983307975864023704872071650693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH4 = N3.frac (38532332182837445303722292) (336571969049169974210475099) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336571969049169974210475099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1144249397471064960341569043996552003386410295950099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (38532332182837445303722292 : Int) * (1144249397471064960341569043996552003386410295950099 : Int) = (4861267854351508011237263913663786259105598054228 : Int) * 3399716859082524992025001 * 336571969049169974210475099 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH4) = N3.frac (4861267854351508011237263913663786259105598054228) (1144249397471064960341569043996552003386410295950099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1144249397471064960341569043996552003386410295950099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8009745782297454722390983307975864023704872071650693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1144249397471064960341569043996552003386410295950099 + (4861267854351508011237263913663786259105598054228 : Int) * 7) * (8009745782297454722390983307975864023704872071650693 : Int) = (1178278272451525516420229891392198507200149482329695 : Int) * 7 * 1144249397471064960341569043996552003386410295950099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH4)) = N3.frac (1178278272451525516420229891392198507200149482329695) (8009745782297454722390983307975864023704872071650693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8009745782297454722390983307975864023704872071650693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8009745782297454722390983307975864023704872071650693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1178278272451525516420229891392198507200149482329695 : Int) * 8009745782297454722390983307975864023704872071650693 = (1178278272451525516420229891392198507200149482329695 : Int) * 8009745782297454722390983307975864023704872071650693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH4)) = q11EdgeS003G010082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 3 2 q11EdgeS003G010082P04LogH4 q11EdgeS003G010082P04LogH3 q11EdgeS003G010082P04LogH4_exact hBridge32
theorem q11EdgeS003G010082P04LogH2_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 2 4 = q11EdgeS003G010082P04LogH2 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH2 = N3.frac (27974130114673527389762505870961613955495100003201663438609276707819824591968) (136154338865209023896540867943010154351791839554305769528319646866413974878465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH3 = N3.frac (1178278272451525516420229891392198507200149482329695) (8009745782297454722390983307975864023704872071650693) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8009745782297454722390983307975864023704872071650693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27230867773041804779308173588602030870358367910861153905663929373282794975693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (1178278272451525516420229891392198507200149482329695 : Int) * (27230867773041804779308173588602030870358367910861153905663929373282794975693 : Int) = (148652468326344522090866456471916617027346418468101906589069466907405923255 : Int) * 3399716859082524992025001 * 8009745782297454722390983307975864023704872071650693 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH3) = N3.frac (148652468326344522090866456471916617027346418468101906589069466907405923255) (27230867773041804779308173588602030870358367910861153905663929373282794975693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27230867773041804779308173588602030870358367910861153905663929373282794975693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136154338865209023896540867943010154351791839554305769528319646866413974878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27230867773041804779308173588602030870358367910861153905663929373282794975693 + (148652468326344522090866456471916617027346418468101906589069466907405923255 : Int) * 5) * (136154338865209023896540867943010154351791839554305769528319646866413974878465 : Int) = (27974130114673527389762505870961613955495100003201663438609276707819824591968 : Int) * 5 * 27230867773041804779308173588602030870358367910861153905663929373282794975693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH3)) = N3.frac (27974130114673527389762505870961613955495100003201663438609276707819824591968) (136154338865209023896540867943010154351791839554305769528319646866413974878465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136154338865209023896540867943010154351791839554305769528319646866413974878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136154338865209023896540867943010154351791839554305769528319646866413974878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27974130114673527389762505870961613955495100003201663438609276707819824591968 : Int) * 136154338865209023896540867943010154351791839554305769528319646866413974878465 = (27974130114673527389762505870961613955495100003201663438609276707819824591968 : Int) * 136154338865209023896540867943010154351791839554305769528319646866413974878465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH3)) = q11EdgeS003G010082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 2 3 q11EdgeS003G010082P04LogH3 q11EdgeS003G010082P04LogH2 q11EdgeS003G010082P04LogH3_exact hBridge32
theorem q11EdgeS003G010082P04LogH1_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 1 5 = q11EdgeS003G010082P04LogH1 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH1 = N3.frac (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267) (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH2 = N3.frac (27974130114673527389762505870961613955495100003201663438609276707819824591968) (136154338865209023896540867943010154351791839554305769528319646866413974878465) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136154338865209023896540867943010154351791839554305769528319646866413974878465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (27974130114673527389762505870961613955495100003201663438609276707819824591968 : Int) * (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) = (3529237182806173601747115276102798499758838591234920684280131265348008075048216003299184998089782112 : Int) * 3399716859082524992025001 * 136154338865209023896540867943010154351791839554305769528319646866413974878465 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH2) = N3.frac (3529237182806173601747115276102798499758838591234920684280131265348008075048216003299184998089782112) (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 + (3529237182806173601747115276102798499758838591234920684280131265348008075048216003299184998089782112 : Int) * 3) * (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) = (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267 : Int) * 3 * 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH2)) = N3.frac (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267) (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267 : Int) * 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 = (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267 : Int) * 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH2)) = q11EdgeS003G010082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 1 4 q11EdgeS003G010082P04LogH2 q11EdgeS003G010082P04LogH1 q11EdgeS003G010082P04LogH2_exact hBridge32
theorem q11EdgeS003G010082P04LogH0_exact : hsum (q11EdgeS003G010082P04LogY ^ 2) 0 6 = q11EdgeS003G010082P04LogH0 := by
  have hBridge1 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt2 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge6 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge8 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P04LogH0 = N3.frac (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468) (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P04LogH1 = N3.frac (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267) (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465) := rfl
  have hInt19 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (126160748103296710160809 : Int) * (157824637608568234544755288252670534406120945749448238791023563388431252222578580796057765292495283267 : Int) * (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) = (19911274349828665526492755231090345878746022360935603918478538990140034789224284862711879471872230847336807346920025576883003 : Int) * 3399716859082524992025001 * 462886201277286182829024518929703207719086321474639954320230296369249732442591094378275740883216503465 := rfl
  have hBridge23 : ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH1) = N3.frac (19911274349828665526492755231090345878746022360935603918478538990140034789224284862711879471872230847336807346920025576883003) (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 + (19911274349828665526492755231090345878746022360935603918478538990140034789224284862711879471872230847336807346920025576883003 : Int) * 1) * (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) = (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468 : Int) * 1 * 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH1)) = N3.frac (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468) (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468 : Int) * 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 = (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468 : Int) * 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P04LogY ^ 2) * q11EdgeS003G010082P04LogH1)) = q11EdgeS003G010082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 0 5 q11EdgeS003G010082P04LogH1 q11EdgeS003G010082P04LogH0 q11EdgeS003G010082P04LogH1_exact hBridge32
theorem q11EdgeS003G010082P04LogP0_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P04LogP0 := by
  have hBridge1 : q11EdgeS003G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P04LogP1_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P04LogP1 := by
  have hBridge1 : q11EdgeS003G010082P04LogP1 = N3.frac (126160748103296710160809) (3399716859082524992025001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (126160748103296710160809 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP0 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126160748103296710160809 : Int) * 3399716859082524992025001 = (126160748103296710160809 : Int) * 3399716859082524992025001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP0 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 0 q11EdgeS003G010082P04LogP0 q11EdgeS003G010082P04LogP1 q11EdgeS003G010082P04LogP0_exact hBridge19
theorem q11EdgeS003G010082P04LogP2_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P04LogP2 := by
  have hBridge1 : q11EdgeS003G010082P04LogP2 = N3.frac (15916534361983484450323937780310181302639534481) (11558074721929949094359283272692444478650609050001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP1 = N3.frac (126160748103296710160809) (3399716859082524992025001) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11558074721929949094359283272692444478650609050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126160748103296710160809 : Int) * (126160748103296710160809 : Int) * (11558074721929949094359283272692444478650609050001 : Int) = (15916534361983484450323937780310181302639534481 : Int) * 3399716859082524992025001 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP1 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (15916534361983484450323937780310181302639534481) (11558074721929949094359283272692444478650609050001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11558074721929949094359283272692444478650609050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11558074721929949094359283272692444478650609050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15916534361983484450323937780310181302639534481 : Int) * 11558074721929949094359283272692444478650609050001 = (15916534361983484450323937780310181302639534481 : Int) * 11558074721929949094359283272692444478650609050001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP1 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 1 q11EdgeS003G010082P04LogP1 q11EdgeS003G010082P04LogP2 q11EdgeS003G010082P04LogP1_exact hBridge19
theorem q11EdgeS003G010082P04LogP3_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P04LogP3 := by
  have hBridge1 : q11EdgeS003G010082P04LogP3 = N3.frac (2008041882319664798653601824940215503079504663074829960915018410355129) (39294181490680814977356671845024575570502695398068043153916204001851075001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP2 = N3.frac (15916534361983484450323937780310181302639534481) (11558074721929949094359283272692444478650609050001) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (11558074721929949094359283272692444478650609050001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39294181490680814977356671845024575570502695398068043153916204001851075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15916534361983484450323937780310181302639534481 : Int) * (126160748103296710160809 : Int) * (39294181490680814977356671845024575570502695398068043153916204001851075001 : Int) = (2008041882319664798653601824940215503079504663074829960915018410355129 : Int) * 11558074721929949094359283272692444478650609050001 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP2 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (2008041882319664798653601824940215503079504663074829960915018410355129) (39294181490680814977356671845024575570502695398068043153916204001851075001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39294181490680814977356671845024575570502695398068043153916204001851075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39294181490680814977356671845024575570502695398068043153916204001851075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2008041882319664798653601824940215503079504663074829960915018410355129 : Int) * 39294181490680814977356671845024575570502695398068043153916204001851075001 = (2008041882319664798653601824940215503079504663074829960915018410355129 : Int) * 39294181490680814977356671845024575570502695398068043153916204001851075001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP2 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 2 q11EdgeS003G010082P04LogP2 q11EdgeS003G010082P04LogP3 q11EdgeS003G010082P04LogP2_exact hBridge19
theorem q11EdgeS003G010082P04LogP4_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P04LogP4 := by
  have hBridge1 : q11EdgeS003G010082P04LogP4 = N3.frac (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361) (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP3 = N3.frac (2008041882319664798653601824940215503079504663074829960915018410355129) (39294181490680814977356671845024575570502695398068043153916204001851075001) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (39294181490680814977356671845024575570502695398068043153916204001851075001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2008041882319664798653601824940215503079504663074829960915018410355129 : Int) * (126160748103296710160809 : Int) * (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 : Int) = (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361 : Int) * 39294181490680814977356671845024575570502695398068043153916204001851075001 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP3 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361) (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361 : Int) * 133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 = (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361 : Int) * 133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP3 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 3 q11EdgeS003G010082P04LogP3 q11EdgeS003G010082P04LogP4 q11EdgeS003G010082P04LogP3_exact hBridge19
theorem q11EdgeS003G010082P04LogP5_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P04LogP5 := by
  have hBridge1 : q11EdgeS003G010082P04LogP5 = N3.frac (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049) (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP4 = N3.frac (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361) (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253336066096201006416147548186295117922713875788927342801849971220524342840389952876387939361 : Int) * (126160748103296710160809 : Int) * (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 : Int) = (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049 : Int) * 133589091277716070080526556689669035416763729141310232127050590582756055538987328824899203718100001 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP4 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049) (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049 : Int) * 454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 = (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049 : Int) * 454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP4 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 4 q11EdgeS003G010082P04LogP4 q11EdgeS003G010082P04LogP5 q11EdgeS003G010082P04LogP4_exact hBridge19
theorem q11EdgeS003G010082P04LogP6_exact : (q11EdgeS003G010082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P04LogP6 := by
  have hBridge1 : q11EdgeS003G010082P04LogP6 = N3.frac (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641) (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001) := rfl
  have hBridge2 : q11EdgeS003G010082P04LogP5 = N3.frac (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049) (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001) := rfl
  have hBridge3 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hInt4 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge8 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge10 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge9.trans hBridge8
  have hInt11 : (454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31961067620242941120632800871889955668862812606278472943912352745174725054249582178895490264968580779769870450703049 : Int) * (126160748103296710160809 : Int) * (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 : Int) = (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641 : Int) * 454165085806365613160312271707788123751325469255636548479268626518167286785081164229852451000006455243210736829881210125001 * 3399716859082524992025001 := rfl
  have hBridge15 : (q11EdgeS003G010082P04LogP5 * (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641) (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641 : Int) * 1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 = (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641 : Int) * 1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 := rfl
  have hBridge19 : (q11EdgeS003G010082P04LogP5 * (q11EdgeS003G010082P04LogY ^ 2)) = q11EdgeS003G010082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04LogY ^ 2) 5 q11EdgeS003G010082P04LogP5 q11EdgeS003G010082P04LogP6 q11EdgeS003G010082P04LogP5_exact hBridge19
def q11EdgeS003G010082P04LogPositive : QI := ⟨((547636327007 : Rat) / 549755813888), ((547636328157 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P04LogPositive_exact : logPos q11EdgeS003G010082P04LogArgument q11EdgeS003G010082P04LogK = q11EdgeS003G010082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P04LogArgument q11EdgeS003G010082P04LogK q11EdgeS003G010082P04LogDown q11EdgeS003G010082P04LogUp q11EdgeS003G010082P04LogY q11EdgeS003G010082P04LogH0 q11EdgeS003G010082P04LogP6 q11EdgeS003G010082P04LogPositive
    q11EdgeS003G010082P04LogDown_exact q11EdgeS003G010082P04LogUp_exact q11EdgeS003G010082P04LogY_exact q11EdgeS003G010082P04LogH0_exact q11EdgeS003G010082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04LogDown = N3.frac (744320484723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P04LogUp = N3.frac (186080121181) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082P04LogY = N3.frac (-355191143053) (1843832112499) := rfl
  have hBridge7 : q11EdgeS003G010082P04LogH0 = N3.frac (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468) (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465) := rfl
  have hBridge8 : q11EdgeS003G010082P04LogP6 = N3.frac (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641) (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (744320484723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744320484722 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1843832112499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1843832112498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-355191143053 : Int) * 1 < (0 : Int) * 1843832112499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355191143052 rfl
  have hBridge16 : q11EdgeS003G010082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082P04LogY) = N3.frac (355191143053) (1843832112499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-355191143053) (1843832112499))
  have hInt18 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-355191143053 : Int) * (1593593296668885515126974776698576194677088773331716244399144329875589683499530518919150622186894598265062010462458418660011468 : Int) * (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) = (-566030224605419983377544893369466708224970215630045915986380383703634396964612738203751351586439234954198606170086850868332297901008531804 : Int) * 1843832112499 * 1573682022319056849600482021467485848798342750970780640480665790885449648710306234056438742715022367417725203115538393083128465 := rfl
  have hBridge22 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0) = N3.frac (-566030224605419983377544893369466708224970215630045915986380383703634396964612738203751351586439234954198606170086850868332297901008531804) (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-566030224605419983377544893369466708224970215630045915986380383703634396964612738203751351586439234954198606170086850868332297901008531804 : Int) * (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) = (-1132060449210839966755089786738933416449940431260091831972760767407268793929225476407502703172878469908397212340173701736664595802017063608 : Int) * 1 * 2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) = N3.frac (-1132060449210839966755089786738933416449940431260091831972760767407268793929225476407502703172878469908397212340173701736664595802017063608) (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2846937073206304536395426496505715682001650204570083284239586713398687907590328041648601546670382141702768056040472966884944611686155294605015387928288879962499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (355191143053 : Int) * (4032232201149902531897244932761417547689776725839051507630996100104292226112086872234280584858510986488477665862588469018507245975896606641 : Int) * (2846937073206304536395426496505715682001650204570083284239586713398687907590328041648601546670382141702768056040472966884944611686155294605015387928288879962499 : Int) = (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 1843832112499 * 1544032699022562754663190116914930817552167529779713309863164901738607219583321281843758357881526428866038953136704850528022960949858886659327150001 := rfl
  have hBridge32 : ((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) = N3.frac (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973) (2846937073206304536395426496505715682001650204570083284239586713398687907590328041648601546670382141702768056040472966884944611686155294605015387928288879962499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1843832112499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-355191143053 : Int) * (-355191143053 : Int) * (3399716859082524992025001 : Int) = (126160748103296710160809 : Int) * 1843832112499 * 1843832112499 := rfl
  have hBridge37 : (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) = N3.frac (126160748103296710160809) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082P04LogY ^ 2) = (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogY) := pow_two q11EdgeS003G010082P04LogY
  have hBridge39 : (q11EdgeS003G010082P04LogY ^ 2) = N3.frac (126160748103296710160809) (3399716859082524992025001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3399716859082524992025001 - (126160748103296710160809 : Int) * 1) * (3399716859082524992025001 : Int) = (3273556110979228281864192 : Int) * 1 * 3399716859082524992025001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2)) = N3.frac (3273556110979228281864192) (3399716859082524992025001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2846937073206304536395426496505715682001650204570083284239586713398687907590328041648601546670382141702768056040472966884944611686155294605015387928288879962499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3399716859082524992025001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2741289536706560158648293838181159981345136021465085599904150464571859849115174447777624383711965920265663722063980314481265036611741044110393909230679839735808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3273556110979228281864192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 3399716859082524992025001 * (2741289536706560158648293838181159981345136021465085599904150464571859849115174447777624383711965920265663722063980314481265036611741044110393909230679839735808 : Int) = (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 2846937073206304536395426496505715682001650204570083284239586713398687907590328041648601546670382141702768056040472966884944611686155294605015387928288879962499 * (3273556110979228281864192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))) = N3.frac (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973) (2741289536706560158648293838181159981345136021465085599904150464571859849115174447777624383711965920265663722063980314481265036611741044110393909230679839735808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2741289536706560158648293838181159981345136021465085599904150464571859849115174447777624383711965920265663722063980314481265036611741044110393909230679839735808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * (1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 : Int) = (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 1 * 2741289536706560158648293838181159981345136021465085599904150464571859849115174447777624383711965920265663722063980314481265036611741044110393909230679839735808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2)))) = N3.frac (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973) (1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G010082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G010082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((186080121181 : Int) * 1099511627776 - (744320484723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (744320484723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (744320484723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (744320484723 : Int) = (1 : Int) * 1099511627776 * (744320484723 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) / q11EdgeS003G010082P04LogDown) = N3.frac (1) (744320484723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1132060449210839966755089786738933416449940431260091831972760767407268793929225476407502703172878469908397212340173701736664595802017063608 : Int) * 1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 - (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035) * (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) = (-617643901906212115100097599658581741692760218280250453537138369421870285141030175216946727186640266049552703331498052327010276436733014456684001611072647454881271 : Int) * 2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 * 1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) = N3.frac (-617643901906212115100097599658581741692760218280250453537138369421870285141030175216946727186640266049552703331498052327010276436733014456684001611072647454881271) (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-617643901906212115100097599658581741692760218280250453537138369421870285141030175216946727186640266049552703331498052327010276436733014456684001611072647454881271 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) * (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Int) = (150393616118216185616644250074185010466490157516250887657676404559445965169054929421246764238435250131409688304406875558086247056926749064861962028805343606819854861818741256633 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogK : Rat) * L2.lo)) = N3.frac (150393616118216185616644250074185010466490157516250887657676404559445965169054929421246764238435250131409688304406875558086247056926749064861962028805343606819854861818741256633) (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1132060449210839966755089786738933416449940431260091831972760767407268793929225476407502703172878469908397212340173701736664595802017063608 : Int) * 1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 + (1432213164581548101304121220409040026500543934693128505500796456929028768304294070248129688947019881566401020751594195540020865709941750199360700814973 : Int) * 2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035) * (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) = (-617643898597799704916721485646061722547877757063993964396011521715030469634973720434027424913460684581936776913111694390827684739284814666718558650549428572293641 : Int) * 2901605447614245057984132489811064300632236415172717551360598239974321205503021394413492584973027238457860408837597011690204607336749184035 * 1370644768353280079324146919090579990672568010732542799952075232285929924557587223888812191855982960132831861031990157240632518305870522055196954615339919867904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) = N3.frac (-617643898597799704916721485646061722547877757063993964396011521715030469634973720434027424913460684581936776913111694390827684739284814666718558650549428572293641) (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744320484723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-617643898597799704916721485646061722547877757063993964396011521715030469634973720434027424913460684581936776913111694390827684739284814666718558650549428572293641 : Int) * 744320484723 + (1 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) * (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) = (-617643898595672805630808120526442057868510149701405195538154309968975818798718169379958557138622196218656110795770902253425543975050274554153675978867720144456201 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 * 744320484723 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) / q11EdgeS003G010082P04LogDown)) = N3.frac (-617643898595672805630808120526442057868510149701405195538154309968975818798718169379958557138622196218656110795770902253425543975050274554153675978867720144456201) (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-617643898595672805630808120526442057868510149701405195538154309968975818798718169379958557138622196218656110795770902253425543975050274554153675978867720144456201 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120) * (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Int) = (150393616433933816906360557575695226302775638774828663400916540854543949503066131243867982745605555032349605744717780128808023452788054031383815165773144530775064113714782670407 : Int) * 1583094707448038491619389691549619889226816052396086933944646893290249062864013243591578081593660318953420799491948631612930558643280452973752482580717607447429120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) / q11EdgeS003G010082P04LogDown)) + ((q11EdgeS003G010082P04LogK : Rat) * L2.hi)) = N3.frac (150393616433933816906360557575695226302775638774828663400916540854543949503066131243867982745605555032349605744717780128808023452788054031383815165773144530775064113714782670407) (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1095272654014 : Int) * 150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 ≤ (150393616118216185616644250074185010466490157516250887657676404559445965169054929421246764238435250131409688304406875558086247056926749064861962028805343606819854861818741256633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62328813447172702360393354372952326075284245626171707302527305485161168308965100791277113255820659416126922489654323644225732600349722359723854120530090746391750943917587038208 rfl
  have hInt115 : (150393616118216185616644250074185010466490157516250887657676404559445965169054929421246764238435250131409688304406875558086247056926749064861962028805343606819854861818741256633 : Int) * 1099511627776 < ((1095272654014 : Int)+1) * 150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88646862846013341533362528991688852935757019136333531606683556988350438180599150497287385797529819610040069649394122211194433285888418983750770759375381765608249056082412961791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogK : Rat) * L2.lo))) = N3.frac (1095272654014) 1099511627776 := root129_rdn_cert (1095272654014 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1095272656314 : Int)-1) * 150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 < (150393616433933816906360557575695226302775638774828663400916540854543949503066131243867982745605555032349605744717780128808023452788054031383815165773144530775064113714782670407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104455712351425300853274491510224403745807926774077941306037123387181644209065368276892458885748435429505998894576178257022333410858701415039930014957702325303460133276674424831 rfl
  have hInt119 : (150393616433933816906360557575695226302775638774828663400916540854543949503066131243867982745605555032349605744717780128808023452788054031383815165773144530775064113714782670407 : Int) * 1099511627776 ≤ (1095272656314 : Int) * 150975676293186043893755883364641179011041264762505238909210862473511606489564251288564499053350479026166992139048445855420165886238141343474624879905472512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46519963941760743040481391854416775265233337988427297603173739086329962280498883011672040167602043596660993244472267598397832475379439928434694864947770186696539866723325575168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) / q11EdgeS003G010082P04LogDown)) + ((q11EdgeS003G010082P04LogK : Rat) * L2.hi))) = N3.frac (1095272656314) 1099511627776 := root129_rup_cert (1095272656314 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082P04LogPositive.lo = N3.frac (547636327007) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G010082P04LogPositive.hi = N3.frac (547636328157) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1095272654014 : Int) * 549755813888 = (547636327007 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogK : Rat) * L2.lo))) = q11EdgeS003G010082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1095272656314 : Int) * 549755813888 = (547636328157 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082P04LogY * q11EdgeS003G010082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P04LogY) * q11EdgeS003G010082P04LogP6) / ((1 : Rat) - (q11EdgeS003G010082P04LogY ^ 2))))) + ((q11EdgeS003G010082P04LogUp - q11EdgeS003G010082P04LogDown) / q11EdgeS003G010082P04LogDown)) + ((q11EdgeS003G010082P04LogK : Rat) * L2.hi))) = q11EdgeS003G010082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082P04LogValue : QI := ⟨((547636327007 : Rat) / 549755813888), ((547636328157 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P04LogValue_exact : logI q11EdgeS003G010082P04LogArgument = q11EdgeS003G010082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P04LogArgument q11EdgeS003G010082P04LogK q11EdgeS003G010082P04LogPositive q11EdgeS003G010082P04LogValue q11EdgeS003G010082P04LogK_exact q11EdgeS003G010082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04LogArgument = N3.frac (270438979315831662663708544154632853828681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (270438979315831662663708544154632853828681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270438979315831662663708544154632853828680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P04LogPositive.lo = N3.frac (547636327007) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082P04LogPositive.hi = N3.frac (547636328157) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G010082P04LogValue.lo = N3.frac (547636327007) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082P04LogValue.hi = N3.frac (547636328157) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (547636327007 : Int) * 549755813888 = (547636327007 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082P04LogPositive.lo = q11EdgeS003G010082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (547636328157 : Int) * 549755813888 = (547636328157 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G010082P04LogPositive.hi = q11EdgeS003G010082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P04AtanMagnitude : Rat := ((514449740794623151459 : Rat) / 76029228012500000000)
def q11EdgeS003G010082P04AtanReduced : Rat := ((76029228012500000000 : Rat) / 514449740794623151459)
def q11EdgeS003G010082P04AtanRatio : Rat := ((-210332828744623151459 : Rat) / 2133828191190992605836)
def q11EdgeS003G010082P04AtanDown : Rat := ((-54189787131 : Rat) / 549755813888)
def q11EdgeS003G010082P04AtanUp : Rat := ((-108379574261 : Rat) / 1099511627776)
def q11EdgeS003G010082P04AtanIndex : Nat := 1
theorem q11EdgeS003G010082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P04AtanArgument = q11EdgeS003G010082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P04AtanArgument = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (514449740794623151459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514449740794623151459 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P04AtanMagnitude = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (514449740794623151459 : Int) * 76029228012500000000 = (514449740794623151459 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082P04AtanArgument = q11EdgeS003G010082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P04AtanMagnitude = q11EdgeS003G010082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P04AtanMagnitude = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (514449740794623151459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438420512782123151458 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (514449740794623151459 : Int) = (76029228012500000000 : Int) * 1 * (514449740794623151459 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P04AtanMagnitude) = N3.frac (76029228012500000000) (514449740794623151459) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P04AtanReduced = N3.frac (76029228012500000000) (514449740794623151459) := rfl
  have hInt14 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 514449740794623151459 = (76029228012500000000 : Int) * 514449740794623151459 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P04AtanMagnitude) = q11EdgeS003G010082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P04AtanIndex_exact : atIdx q11EdgeS003G010082P04AtanReduced = q11EdgeS003G010082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P04AtanReduced = N3.frac (76029228012500000000) (514449740794623151459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (514449740794623151459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514449740794623151458 rfl
  have hInt12 : (1 : Int) * 514449740794623151459 ≤ (76029228012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93784083305376848541 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (514449740794623151459 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514449740794623151458 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (76029228012500000000 : Int) * 8 < (3 : Int) * 514449740794623151459 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935115398283869454376 rfl
  have hBridge25 : q11EdgeS003G010082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P04AtanIndex]
theorem q11EdgeS003G010082P04AtanRatio_exact : (q11EdgeS003G010082P04AtanReduced - (q11EdgeS003G010082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P04AtanReduced * ((q11EdgeS003G010082P04AtanIndex : Rat) / 4)) = q11EdgeS003G010082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P04AtanReduced = N3.frac (76029228012500000000) (514449740794623151459) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2057798963178492605836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 4 - (1 : Int) * 514449740794623151459) * (2057798963178492605836 : Int) = (-210332828744623151459 : Int) * 514449740794623151459 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P04AtanReduced - ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-210332828744623151459) (2057798963178492605836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (1 : Int) * (514449740794623151459 : Int) = (19007307003125000000 : Int) * 514449740794623151459 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P04AtanReduced * ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (19007307003125000000) (514449740794623151459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 514449740794623151459 + (19007307003125000000 : Int) * 1) * (514449740794623151459 : Int) = (533457047797748151459 : Int) * 1 * 514449740794623151459 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P04AtanReduced * ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (533457047797748151459) (514449740794623151459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2057798963178492605836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (514449740794623151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2133828191190992605836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (533457047797748151459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-210332828744623151459 : Int) * 514449740794623151459 * (2133828191190992605836 : Int) = (-210332828744623151459 : Int) * 2057798963178492605836 * (533457047797748151459 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P04AtanReduced - ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P04AtanReduced * ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-210332828744623151459) (2133828191190992605836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P04AtanRatio = N3.frac (-210332828744623151459) (2133828191190992605836) := rfl
  have hInt35 : (2133828191190992605836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2133828191190992605836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-210332828744623151459 : Int) * 2133828191190992605836 = (-210332828744623151459 : Int) * 2133828191190992605836 := rfl
  have hBridge38 : ((q11EdgeS003G010082P04AtanReduced - ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P04AtanReduced * ((q11EdgeS003G010082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P04AtanDown_exact : rdn q11EdgeS003G010082P04AtanRatio = q11EdgeS003G010082P04AtanDown := by
  have hBridge1 : q11EdgeS003G010082P04AtanRatio = N3.frac (-210332828744623151459) (2133828191190992605836) := rfl
  have hInt2 : 0 < (2133828191190992605836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-108379574262 : Int) * 2133828191190992605836 ≤ (-210332828744623151459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1802073481315577267848 rfl
  have hInt4 : (-210332828744623151459 : Int) * 1099511627776 < ((-108379574262 : Int)+1) * 2133828191190992605836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331754709875415337987 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P04AtanRatio) = N3.frac (-108379574262) 1099511627776 := root129_rdn_cert (-108379574262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108379574262 : Int) * 549755813888 = (-54189787131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P04AtanRatio) = q11EdgeS003G010082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P04AtanUp_exact : rup q11EdgeS003G010082P04AtanRatio = q11EdgeS003G010082P04AtanUp := by
  have hBridge1 : q11EdgeS003G010082P04AtanRatio = N3.frac (-210332828744623151459) (2133828191190992605836) := rfl
  have hInt2 : 0 < (2133828191190992605836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-108379574261 : Int)-1) * 2133828191190992605836 < (-210332828744623151459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1802073481315577267847 rfl
  have hInt4 : (-210332828744623151459 : Int) * 1099511627776 ≤ (-108379574261 : Int) * 2133828191190992605836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331754709875415337988 rfl
  have hBridge5 : (rup q11EdgeS003G010082P04AtanRatio) = N3.frac (-108379574261) 1099511627776 := root129_rup_cert (-108379574261 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P04AtanUp = N3.frac (-108379574261) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-108379574261 : Int) * 1099511627776 = (-108379574261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P04AtanRatio) = q11EdgeS003G010082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P04AtanH0 : Rat := ((967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G010082P04AtanH1 : Rat := ((3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G010082P04AtanH2 : Rat := ((2111095593242092039125026081085934501352918771713911586493517335962089413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G010082P04AtanH3 : Rat := ((997249574466836996411542994203705515482742567191 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G010082P04AtanH4 : Rat := ((3298117206676502391541535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G010082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P04AtanP1 : Rat := ((2936533029303093211161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G010082P04AtanP2 : Rat := ((8623226232188001291971761367989886534967921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G010082P04AtanP3 : Rat := ((25322388649972930060651382083046663030252924377618171690014166281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G010082P04AtanP4 : Rat := ((74360030651495273169196911749172240823474292934759891257942537776326811084688499062241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G010082P04AtanP5 : Rat := ((218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G010082P04AtanP6 : Rat := ((641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G010082P04AtanH6_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 6 0 = q11EdgeS003G010082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P04AtanH5_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 5 1 = q11EdgeS003G010082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2936533029303093211161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH6)) = q11EdgeS003G010082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 5 0 q11EdgeS003G010082P04AtanH6 q11EdgeS003G010082P04AtanH5 q11EdgeS003G010082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9cc846c53776fd2e : q11EdgeS003G010082P04AtanH4 = N3.frac (3298117206676502391541535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanH4_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 4 2 = q11EdgeS003G010082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH4 = N3.frac (3298117206676502391541535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9cc846c53776fd2e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2936533029303093211161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2936533029303093211161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH5) = N3.frac (-2936533029303093211161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2936533029303093211161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3298117206676502391541535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH5)) = N3.frac (3298117206676502391541535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3298117206676502391541535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3298117206676502391541535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH5)) = q11EdgeS003G010082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 4 1 q11EdgeS003G010082P04AtanH5 q11EdgeS003G010082P04AtanH4 q11EdgeS003G010082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70c79eaf23d07eb9 : q11EdgeS003G010082P04AtanH3 = N3.frac (997249574466836996411542994203705515482742567191) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanH3_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 3 3 = q11EdgeS003G010082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH3 = N3.frac (997249574466836996411542994203705515482742567191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70c79eaf23d07eb9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH4 = N3.frac (3298117206676502391541535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9cc846c53776fd2e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2936533029303093211161 : Int) * (3298117206676502391541535 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1076114456879822836212904041248437218673008015 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH4) = N3.frac (-1076114456879822836212904041248437218673008015) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1076114456879822836212904041248437218673008015 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997249574466836996411542994203705515482742567191 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH4)) = N3.frac (997249574466836996411542994203705515482742567191) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997249574466836996411542994203705515482742567191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997249574466836996411542994203705515482742567191 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH4)) = q11EdgeS003G010082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 3 2 q11EdgeS003G010082P04AtanH4 q11EdgeS003G010082P04AtanH3 q11EdgeS003G010082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_242b1404ac411d2d : q11EdgeS003G010082P04AtanH2 = N3.frac (2111095593242092039125026081085934501352918771713911586493517335962089413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanH2_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 2 4 = q11EdgeS003G010082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH2 = N3.frac (2111095593242092039125026081085934501352918771713911586493517335962089413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_242b1404ac411d2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH3 = N3.frac (997249574466836996411542994203705515482742567191) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_70c79eaf23d07eb9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2936533029303093211161 : Int) * (997249574466836996411542994203705515482742567191 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2928456313880321480975744899077867600404558342913494499308024993618751 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH3) = N3.frac (-2928456313880321480975744899077867600404558342913494499308024993618751) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2928456313880321480975744899077867600404558342913494499308024993618751 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111095593242092039125026081085934501352918771713911586493517335962089413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH3)) = N3.frac (2111095593242092039125026081085934501352918771713911586493517335962089413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111095593242092039125026081085934501352918771713911586493517335962089413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111095593242092039125026081085934501352918771713911586493517335962089413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH3)) = q11EdgeS003G010082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 2 3 q11EdgeS003G010082P04AtanH3 q11EdgeS003G010082P04AtanH2 q11EdgeS003G010082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf503e70f738237c : q11EdgeS003G010082P04AtanH1 = N3.frac (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanH1_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 1 5 = q11EdgeS003G010082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH1 = N3.frac (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf503e70f738237c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH2 = N3.frac (2111095593242092039125026081085934501352918771713911586493517335962089413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_242b1404ac411d2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2936533029303093211161 : Int) * (2111095593242092039125026081085934501352918771713911586493517335962089413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6199301937571611208372181314603197454227702612697587761982769309803129218592093722545171538493 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH2) = N3.frac (-6199301937571611208372181314603197454227702612697587761982769309803129218592093722545171538493) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6199301937571611208372181314603197454227702612697587761982769309803129218592093722545171538493 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH2)) = N3.frac (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH2)) = q11EdgeS003G010082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 1 4 q11EdgeS003G010082P04AtanH2 q11EdgeS003G010082P04AtanH1 q11EdgeS003G010082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f8589ab504b61c7 : q11EdgeS003G010082P04AtanH0 = N3.frac (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanH0_exact : hsum (-q11EdgeS003G010082P04AtanDown ^ 2) 0 6 = q11EdgeS003G010082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge8 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (-2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P04AtanH0 = N3.frac (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f8589ab504b61c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P04AtanH1 = N3.frac (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bf503e70f738237c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2936533029303093211161 : Int) * (3193726347427716344976771568850243392489040490237342066517219735084475746819015171015334811441481 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3126160968592338337092935343016314341163555330215410926061572142433494974897358407547404359523336485983098639842523147 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH1) = N3.frac (-3126160968592338337092935343016314341163555330215410926061572142433494974897358407547404359523336485983098639842523147) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3126160968592338337092935343016314341163555330215410926061572142433494974897358407547404359523336485983098639842523147 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH1)) = N3.frac (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P04AtanDown ^ 2)) * q11EdgeS003G010082P04AtanH1)) = q11EdgeS003G010082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P04AtanDown ^ 2) 0 5 q11EdgeS003G010082P04AtanH1 q11EdgeS003G010082P04AtanH0 q11EdgeS003G010082P04AtanH1_exact hBridge33
theorem q11EdgeS003G010082P04AtanP0_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_86968dacdd600457 : q11EdgeS003G010082P04AtanP1 = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP1_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP1 = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86968dacdd600457
  have hBridge2 : q11EdgeS003G010082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP0 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2936533029303093211161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2936533029303093211161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP0 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 0 q11EdgeS003G010082P04AtanP0 q11EdgeS003G010082P04AtanP1 q11EdgeS003G010082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_546faae75b6b8219 : q11EdgeS003G010082P04AtanP2 = N3.frac (8623226232188001291971761367989886534967921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP2_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP2 = N3.frac (8623226232188001291971761367989886534967921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_546faae75b6b8219
  have hBridge2 : q11EdgeS003G010082P04AtanP1 = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_86968dacdd600457
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2936533029303093211161 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8623226232188001291971761367989886534967921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP1 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (8623226232188001291971761367989886534967921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8623226232188001291971761367989886534967921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8623226232188001291971761367989886534967921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP1 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 1 q11EdgeS003G010082P04AtanP1 q11EdgeS003G010082P04AtanP2 q11EdgeS003G010082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee33e2d67000368e : q11EdgeS003G010082P04AtanP3 = N3.frac (25322388649972930060651382083046663030252924377618171690014166281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP3_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP3 = N3.frac (25322388649972930060651382083046663030252924377618171690014166281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee33e2d67000368e
  have hBridge2 : q11EdgeS003G010082P04AtanP2 = N3.frac (8623226232188001291971761367989886534967921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_546faae75b6b8219
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8623226232188001291971761367989886534967921 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (25322388649972930060651382083046663030252924377618171690014166281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP2 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (25322388649972930060651382083046663030252924377618171690014166281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25322388649972930060651382083046663030252924377618171690014166281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (25322388649972930060651382083046663030252924377618171690014166281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP2 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 2 q11EdgeS003G010082P04AtanP2 q11EdgeS003G010082P04AtanP3 q11EdgeS003G010082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97bf6b3c569bf938 : q11EdgeS003G010082P04AtanP4 = N3.frac (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP4_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP4 = N3.frac (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97bf6b3c569bf938
  have hBridge2 : q11EdgeS003G010082P04AtanP3 = N3.frac (25322388649972930060651382083046663030252924377618171690014166281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ee33e2d67000368e
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25322388649972930060651382083046663030252924377618171690014166281 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP3 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP3 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 3 q11EdgeS003G010082P04AtanP3 q11EdgeS003G010082P04AtanP4 q11EdgeS003G010082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7d4b3864452f0e3 : q11EdgeS003G010082P04AtanP5 = N3.frac (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP5_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP5 = N3.frac (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7d4b3864452f0e3
  have hBridge2 : q11EdgeS003G010082P04AtanP4 = N3.frac (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97bf6b3c569bf938
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74360030651495273169196911749172240823474292934759891257942537776326811084688499062241 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP4 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP4 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 4 q11EdgeS003G010082P04AtanP4 q11EdgeS003G010082P04AtanP5 q11EdgeS003G010082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e94d6ddab257c0dd : q11EdgeS003G010082P04AtanP6 = N3.frac (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanP6_exact : (q11EdgeS003G010082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P04AtanP6 = N3.frac (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e94d6ddab257c0dd
  have hBridge2 : q11EdgeS003G010082P04AtanP5 = N3.frac (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d7d4b3864452f0e3
  have hBridge3 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-54189787131 : Int) * (-54189787131 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2936533029303093211161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P04AtanDown ^ 2) = (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanDown) := pow_two q11EdgeS003G010082P04AtanDown
  have hBridge10 : (q11EdgeS003G010082P04AtanDown ^ 2) = N3.frac (2936533029303093211161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (218360686068106278370916325987307225841655363590212601257526970882140870569075535211743469958168961894871801 : Int) * (2936533029303093211161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P04AtanP5 * (q11EdgeS003G010082P04AtanDown ^ 2)) = N3.frac (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P04AtanP5 * (q11EdgeS003G010082P04AtanDown ^ 2)) = q11EdgeS003G010082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P04AtanDown ^ 2) 5 q11EdgeS003G010082P04AtanP5 q11EdgeS003G010082P04AtanP6 q11EdgeS003G010082P04AtanP5_exact hBridge19
def q11EdgeS003G010082P04AtanSeries : QI := ⟨((-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211 : Rat) / (5005 * 2 ^ 507)), ((-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G010082P04AtanShifted : QI := ⟨((29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533 : Rat) / (477313995361328125 * 2 ^ 507)), ((29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G010082P04AtanPositive : QI := ⟨((284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Rat) / (477313995361328125 * 2 ^ 507)), ((284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G010082P04AtanValue : QI := ⟨((1565782532417 : Rat) / 1099511627776), ((1565782532419 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1e9bc165894a9f97 : q11EdgeS003G010082P04AtanSeries.lo = N3.frac (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37cdedc5034b966f : q11EdgeS003G010082P04AtanSeries.hi = N3.frac (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanSeries_exact : atser q11EdgeS003G010082P04AtanRatio = q11EdgeS003G010082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P04AtanRatio q11EdgeS003G010082P04AtanDown q11EdgeS003G010082P04AtanUp q11EdgeS003G010082P04AtanH0 q11EdgeS003G010082P04AtanP6 q11EdgeS003G010082P04AtanSeries
    q11EdgeS003G010082P04AtanDown_exact q11EdgeS003G010082P04AtanUp_exact q11EdgeS003G010082P04AtanH0_exact q11EdgeS003G010082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04AtanDown = N3.frac (-54189787131) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082P04AtanUp = N3.frac (-108379574261) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P04AtanH0 = N3.frac (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8f8589ab504b61c7
  have hBridge7 : q11EdgeS003G010082P04AtanP6 = N3.frac (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e94d6ddab257c0dd
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-54189787131 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54189787130 rfl
  have hBridge11 : q11EdgeS003G010082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-54189787131 : Int) * (967739271710567629453462612724522329816001220294053194972184377338181089474793911057700116160840984903492215041317423093 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-52441585132304630083262424854408956996385280525370979860733110874039813637368746630311716353189945929860627711604667527211133616183 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) = N3.frac (-52441585132304630083262424854408956996385280525370979860733110874039813637368746630311716353189945929860627711604667527211133616183) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P04AtanDown) = N3.frac (54189787131) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-54189787131) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (54189787131 : Int) * (641223366940277871450165471314724692527916520025469289791171423879558648983137756472278389637724459353927634361733770463517370961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) = N3.frac (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat)) = N3.frac (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-52441585132304630083262424854408956996385280525370979860733110874039813637368746630311716353189945929860627711604667527211133616183 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) - (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat))) = N3.frac (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-52441585132304630083262424854408956996385280525370979860733110874039813637368746630311716353189945929860627711604667527211133616183 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (34747757757916760643874249165271217793957222495118479512161330903163453370626184631681683437039764659621400294840754073512021533897350902891 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-206043455435862233144182622876274438800227864602205571422565421478677640539690635913691265208493738867343701258016572476223489279394461530455328919899237141 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) + (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat))) = N3.frac (-206043455435862233144182622876274438800227864602205571422565421478677640539690635913691265208493738867343701258016572476223489279394461530455328919899237141) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-108379574261 : Int) * 549755813888 - (-54189787131 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G010082P04AtanUp - q11EdgeS003G010082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-206043455435862233144182622876274438800227864602205571422565421478677640539690635913691265208493738867343701258016572476223489279394461530455328919899237141 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) + (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P04AtanUp - q11EdgeS003G010082P04AtanDown)) = N3.frac (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P04AtanSeries.lo = N3.frac (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e9bc165894a9f97
  have hBridge53 : q11EdgeS003G010082P04AtanSeries.hi = N3.frac (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37cdedc5034b966f
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) - (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat))) = q11EdgeS003G010082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P04AtanDown * q11EdgeS003G010082P04AtanH0) + (((-q11EdgeS003G010082P04AtanDown) * q11EdgeS003G010082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P04AtanUp - q11EdgeS003G010082P04AtanDown)) = q11EdgeS003G010082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e55e1c820b172e3e : q11EdgeS003G010082P04AtanShifted.lo = N3.frac (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02f5b11543d87045 : q11EdgeS003G010082P04AtanShifted.hi = N3.frac (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanShifted_exact : atanS q11EdgeS003G010082P04AtanReduced = q11EdgeS003G010082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P04AtanReduced q11EdgeS003G010082P04AtanRatio q11EdgeS003G010082P04AtanIndex q11EdgeS003G010082P04AtanSeries q11EdgeS003G010082P04AtanShifted
    q11EdgeS003G010082P04AtanIndex_exact q11EdgeS003G010082P04AtanRatio_exact q11EdgeS003G010082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P04AtanSeries.lo = N3.frac (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e9bc165894a9f97
  have hBridge9 : q11EdgeS003G010082P04AtanSeries.hi = N3.frac (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37cdedc5034b966f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-206043455435888988917656218781970221972085123439906918483886662707902004764486071772786647370660133763590221876804480954450516660031065787036429880094463211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P04AtanSeries.lo) = N3.frac (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-206043455433954963674659729673385657777874984065063025804396698259677386562282800763203847370517404389092629808351663566279319339502894499415920000470772501 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P04AtanSeries.hi) = N3.frac (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P04AtanShifted.lo = N3.frac (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e55e1c820b172e3e
  have hBridge21 : q11EdgeS003G010082P04AtanShifted.hi = N3.frac (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02f5b11543d87045
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P04AtanSeries.lo) = q11EdgeS003G010082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P04AtanSeries.hi) = q11EdgeS003G010082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b14baa2d2ed3124e : q11EdgeS003G010082P04AtanPositive.lo = N3.frac (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad07a8877143a6dc : q11EdgeS003G010082P04AtanPositive.hi = N3.frac (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P04AtanPositive_exact : atanP q11EdgeS003G010082P04AtanMagnitude = q11EdgeS003G010082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P04AtanMagnitude q11EdgeS003G010082P04AtanReduced q11EdgeS003G010082P04AtanShifted q11EdgeS003G010082P04AtanPositive
    q11EdgeS003G010082P04AtanReduced_exact q11EdgeS003G010082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04AtanMagnitude = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (514449740794623151459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438420512782123151458 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P04AtanShifted.lo = N3.frac (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e55e1c820b172e3e
  have hBridge24 : q11EdgeS003G010082P04AtanShifted.hi = N3.frac (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02f5b11543d87045
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29343863937615344738359430626522020702563687807920626424031328651102114085126174847139771397849732083458049141946407275524784715078219825631468690375895897452317409538811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P04AtanShifted.hi) = N3.frac (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29343863937430901717806736398667317481297834014815009003716339220771963837965032252449733259383840170217766284781246918369415394097467695561430870886340276647400190774533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P04AtanShifted.lo) = N3.frac (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P04AtanPositive.lo = N3.frac (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b14baa2d2ed3124e
  have hBridge46 : q11EdgeS003G010082P04AtanPositive.hi = N3.frac (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad07a8877143a6dc
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P04AtanShifted.hi) = q11EdgeS003G010082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P04AtanShifted.lo) = q11EdgeS003G010082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P04AtanValue_exact : atanI q11EdgeS003G010082P04AtanArgument = q11EdgeS003G010082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P04AtanArgument q11EdgeS003G010082P04AtanMagnitude q11EdgeS003G010082P04AtanPositive q11EdgeS003G010082P04AtanValue
    q11EdgeS003G010082P04AtanMagnitude_exact q11EdgeS003G010082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04AtanArgument = N3.frac (514449740794623151459) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (514449740794623151459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514449740794623151459 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P04AtanPositive.lo = N3.frac (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b14baa2d2ed3124e
  have hBridge10 : q11EdgeS003G010082P04AtanPositive.hi = N3.frac (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad07a8877143a6dc
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1565782532417 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74279905040691439450508368078983704286020898098894046324314503584040757802282565675305924100048293208769770275028982471054635927421487583294502034288772440225656428560384 rfl
  have hInt13 : (284802362441243391833539557924169690139035607085904332314680996743220492715339071092104558404937368495517059717616487342669513454677261069104639327997245163521599144987909 : Int) * 1099511627776 < ((1565782532417 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125711794086752286860722276850485701925457293312794665484326527877399057273466899012081366086611256431613382240332811418119343186496437126567671800975227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P04AtanPositive.lo) = N3.frac (1565782532417) 1099511627776 := root129_rdn_cert (1565782532417 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1565782532419 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77085452772528760036720354332425133359399980465114091381163709838014827613381745037040924203836266513058748456796616864338834334815580264309903934151371359772639003410431 rfl
  have hInt17 : (284802362441427834855092210647661611991857614103657296766053377130609086521543418844101795618782007732194279025714945448026798538234822168620547043056390407875827232928507 : Int) * 1099511627776 ≤ (1565782532419 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122906246354914966274510290597044272852078210946574620427477321623424987462367719650346365982823283127324404058565177024835144779102344445552269901112628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G010082P04AtanPositive.hi) = N3.frac (1565782532419) 1099511627776 := root129_rup_cert (1565782532419 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P04AtanValue.lo = N3.frac (1565782532417) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G010082P04AtanValue.hi = N3.frac (1565782532419) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565782532417 : Int) * 1099511627776 = (1565782532417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P04AtanPositive.lo) = q11EdgeS003G010082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565782532419 : Int) * 1099511627776 = (1565782532419 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P04AtanPositive.hi) = q11EdgeS003G010082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P04 : EV := ⟨⟨((-521685555889 : Rat) / 1099511627776), ((-521685554015 : Rat) / 1099511627776)⟩, ⟨((547636327007 : Rat) / 1099511627776), ((547636328157 : Rat) / 1099511627776)⟩, ⟨((1565782532417 : Rat) / 1099511627776), ((1565782532419 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G010082P04AtU_exact : edge q11EdgeS003G010082P04U q11EdgeS003G010082Y = q11EdgeS003G010082P04 := by
  refine q11Edge082_exact q11EdgeS003G010082P04U q11EdgeS003G010082Y q11EdgeS003G010082P04LogArgument q11EdgeS003G010082P04AtanArgument q11EdgeS003G010082P04LogValue q11EdgeS003G010082P04AtanValue q11EdgeS003G010082P04
    q11EdgeS003G010082P04LogArgument_exact q11EdgeS003G010082P04AtanArgument_exact q11EdgeS003G010082P04LogValue_exact q11EdgeS003G010082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P04U = N3.frac (514449740794623151459) (316027281943320205000) := rfl
  have hBridge5 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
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
  have hInt17 : 0 < (316027281943320205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316027281943320204999 rfl
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (514449740794623151459 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 514449740794623151459 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P04LogValue.lo = N3.frac (547636327007) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082P04LogValue.hi = N3.frac (547636328157) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (547636327007 : Int) * (1099511627776 : Int) = (547636327007 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) = N3.frac (547636327007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (547636328157 : Int) * (1099511627776 : Int) = (547636328157 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) = N3.frac (547636328157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P04AtanValue.lo = N3.frac (1565782532417) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G010082P04AtanValue.hi = N3.frac (1565782532419) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((547636327007 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-551875300769 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) - (1 : Rat)) = N3.frac (-551875300769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (514449740794623151459 : Int) * (-551875300769 : Int) * (347475671191124891169540014080000 : Int) = (-283912105431566740769446266171971 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) - (1 : Rat))) = N3.frac (-283912105431566740769446266171971) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (1565782532417 : Int) * (2171722944944530569809625088 : Int) = (744032732344511035820078125 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.lo) = N3.frac (744032732344511035820078125) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-283912105431566740769446266171971 : Int) * 2171722944944530569809625088 + (744032732344511035820078125 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (-164866868256444975038233766171971 : Int) * 347475671191124891169540014080000 * 2171722944944530569809625088 := rfl
  have hBridge57 : ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.lo)) = N3.frac (-164866868256444975038233766171971) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((547636328157 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-551875299619 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) - (1 : Rat)) = N3.frac (-551875299619) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (514449740794623151459 : Int) * (-551875299619 : Int) * (347475671191124891169540014080000 : Int) = (-283912104839949538855629641994121 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) - (1 : Rat))) = N3.frac (-283912104839949538855629641994121) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (1565782532419 : Int) * (2171722944944530569809625088 : Int) = (744032732345461401170234375 : Int) * 63205456388664041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.hi) = N3.frac (744032732345461401170234375) (2171722944944530569809625088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2171722944944530569809625088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (347475671191124891169540014080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-283912104839949538855629641994121 : Int) * 2171722944944530569809625088 + (744032732345461401170234375 : Int) * 347475671191124891169540014080000) * (347475671191124891169540014080000 : Int) = (-164866867664675714668392141994121 : Int) * 347475671191124891169540014080000 * 2171722944944530569809625088 := rfl
  have hBridge77 : ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.hi)) = N3.frac (-164866867664675714668392141994121) (347475671191124891169540014080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-521685555889 : Int) * 347475671191124891169540014080000 ≤ (-164866868256444975038233766171971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270214105742013510002888360853504 rfl
  have hInt80 : (-164866868256444975038233766171971 : Int) * 1099511627776 < ((-521685555889 : Int)+1) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77261565449111381166651653226495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.lo))) = N3.frac (-521685555889) 1099511627776 := root129_rdn_cert (-521685555889 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (347475671191124891169540014080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-521685554015 : Int)-1) * 347475671191124891169540014080000 < (-164866867664675714668392141994121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105464701809224328561933212975103 rfl
  have hInt84 : (-164866867664675714668392141994121 : Int) * 1099511627776 ≤ (-521685554015 : Int) * 347475671191124891169540014080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242010969381900562607606801104896 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.hi))) = N3.frac (-521685554015) 1099511627776 := root129_rup_cert (-521685554015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P04.g.lo = N3.frac (-521685555889) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-521685555889 : Int) * 1099511627776 = (-521685555889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.lo))) = q11EdgeS003G010082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P04.g.hi = N3.frac (-521685554015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-521685554015 : Int) * 1099511627776 = (-521685554015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P04AtanValue.hi))) = q11EdgeS003G010082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P04.l.lo = N3.frac (547636327007) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (547636327007 : Int) * 1099511627776 = (547636327007 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.lo) = q11EdgeS003G010082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P04.l.hi = N3.frac (547636328157) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (547636328157 : Int) * 1099511627776 = (547636328157 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P04LogValue.hi) = q11EdgeS003G010082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P04.a.lo = N3.frac (1565782532417) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1565782532417 : Int) * 1099511627776 = (1565782532417 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G010082P04AtanValue.lo = q11EdgeS003G010082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P04.a.hi = N3.frac (1565782532419) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1565782532419 : Int) * 1099511627776 = (1565782532419 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G010082P04AtanValue.hi = q11EdgeS003G010082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P04_exact : edge (q11EdgeS003G010082X - pinnedEdge 4) q11EdgeS003G010082Y = q11EdgeS003G010082P04 := by
  rw [q11EdgeS003G010082P04U_exact]
  exact q11EdgeS003G010082P04AtU_exact

end Li2Lean.P0.Q11Data
end
