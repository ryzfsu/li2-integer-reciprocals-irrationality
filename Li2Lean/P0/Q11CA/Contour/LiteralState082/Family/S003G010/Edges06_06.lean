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
def q11EdgeS003G010082P06U : Rat := ((435442920308793100209 : Rat) / 316027281943320205000)
def q11EdgeS003G010082P06LogArgument : Rat := ((195390980359226653257228569296685515843681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082P06AtanArgument : Rat := ((435442920308793100209 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082P06U_exact : q11EdgeS003G010082X - pinnedEdge 6 = q11EdgeS003G010082P06U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (32 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (435442920308793100209 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 6) = N3.frac (435442920308793100209) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P06U = N3.frac (435442920308793100209) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (435442920308793100209 : Int) * 316027281943320205000 = (435442920308793100209 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 6) = q11EdgeS003G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P06LogArgument_exact : q11EdgeS003G010082P06U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P06LogArgument := by
  have hBridge1 : q11EdgeS003G010082P06U = N3.frac (435442920308793100209) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (435442920308793100209 : Int) * (435442920308793100209 : Int) * (99873242932482800886878219161242025000000 : Int) = (189610536847049938557072319296685515843681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082P06U * q11EdgeS003G010082P06U) = N3.frac (189610536847049938557072319296685515843681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06U ^ 2) = (q11EdgeS003G010082P06U * q11EdgeS003G010082P06U) := pow_two q11EdgeS003G010082P06U
  have hBridge8 : (q11EdgeS003G010082P06U ^ 2) = N3.frac (189610536847049938557072319296685515843681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((189610536847049938557072319296685515843681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P06U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P06LogArgument = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 = (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P06U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P06AtanArgument_exact : q11EdgeS003G010082P06U / q11EdgeS003G010082Y = q11EdgeS003G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P06U = N3.frac (435442920308793100209) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (435442920308793100209 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (435442920308793100209 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P06U / q11EdgeS003G010082Y) = N3.frac (435442920308793100209) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P06AtanArgument = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (435442920308793100209 : Int) * 76029228012500000000 = (435442920308793100209 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P06U / q11EdgeS003G010082Y) = q11EdgeS003G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P06LogK : Int := 1
def q11EdgeS003G010082P06LogDown : Rat := ((537768296491 : Rat) / 549755813888)
def q11EdgeS003G010082P06LogUp : Rat := ((1075536592983 : Rat) / 1099511627776)
def q11EdgeS003G010082P06LogY : Rat := ((-11987517397 : Rat) / 1087524110379)
theorem q11EdgeS003G010082P06LogK_exact : logRed q11EdgeS003G010082P06LogArgument = q11EdgeS003G010082P06LogK := by
  have hBridge1 : q11EdgeS003G010082P06LogArgument = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (20427917450441459151260996147399836026721 : Int) * 195390980359226653257228569296685515843681 + (-39964966593078720413094357783245587757247 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P06LogArgument.num = (195390980359226653257228569296685515843681 : Int) ∧ q11EdgeS003G010082P06LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (20427917450441459151260996147399836026721) (-39964966593078720413094357783245587757247) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 195390980359226653257228569296685515843681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (195390980359226653257228569296685515843681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 195390980359226653257228569296685515843681 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (195390980359226653257228569296685515843681 : Int) * 1 * (199746485864965601773756438322484050000000 : Int) = (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P06LogArgument / pow2z (1 : Int)) = N3.frac (195390980359226653257228569296685515843681) (199746485864965601773756438322484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (199746485864965601773756438322484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199746485864965601773756438322484049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (195390980359226653257228569296685515843681 : Int) * 3 ≤ (4 : Int) * 199746485864965601773756438322484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212813002382182447323340045399879652468957 rfl
  have hBridge42 : (q11EdgeS003G010082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (199746485864965601773756438322484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199746485864965601773756438322484049999999 rfl
  have hInt45 : (2 : Int) * 199746485864965601773756438322484050000000 ≤ (195390980359226653257228569296685515843681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186679969347748756224172831245088447531043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 195390980359226653257228569296685515843681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G010082P06LogDown_exact : rdn (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK) = q11EdgeS003G010082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogArgument = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199746485864965601773756438322484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195390980359226653257228569296685515843681 : Int) * 1 * (199746485864965601773756438322484050000000 : Int) = (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK) = N3.frac (195390980359226653257228569296685515843681) (199746485864965601773756438322484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199746485864965601773756438322484050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1075536592982 : Int) * 199746485864965601773756438322484050000000 ≤ (195390980359226653257228569296685515843681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189418095008741012638792462810997173683456 rfl
  have hInt18 : (195390980359226653257228569296685515843681 : Int) * 1099511627776 < ((1075536592982 : Int)+1) * 199746485864965601773756438322484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10328390856224589134963975511486876316543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK)) = N3.frac (1075536592982) 1099511627776 := root129_rdn_cert (1075536592982 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P06LogDown = N3.frac (537768296491) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075536592982 : Int) * 549755813888 = (537768296491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK)) = q11EdgeS003G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P06LogUp_exact : rup (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK) = q11EdgeS003G010082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogArgument = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199746485864965601773756438322484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195390980359226653257228569296685515843681 : Int) * 1 * (199746485864965601773756438322484050000000 : Int) = (195390980359226653257228569296685515843681 : Int) * 99873242932482800886878219161242025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK) = N3.frac (195390980359226653257228569296685515843681) (199746485864965601773756438322484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (199746485864965601773756438322484050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1075536592983 : Int)-1) * 199746485864965601773756438322484050000000 < (195390980359226653257228569296685515843681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189418095008741012638792462810997173683455 rfl
  have hInt18 : (195390980359226653257228569296685515843681 : Int) * 1099511627776 ≤ (1075536592983 : Int) * 199746485864965601773756438322484050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10328390856224589134963975511486876316544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK)) = N3.frac (1075536592983) 1099511627776 := root129_rup_cert (1075536592983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P06LogUp = N3.frac (1075536592983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1075536592983 : Int) * 1099511627776 = (1075536592983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P06LogArgument / pow2z q11EdgeS003G010082P06LogK)) = q11EdgeS003G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P06LogY_exact : logCoordinate q11EdgeS003G010082P06LogDown = q11EdgeS003G010082P06LogY := by
  have hBridge1 : q11EdgeS003G010082P06LogDown = N3.frac (537768296491) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((537768296491 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-11987517397 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P06LogDown - (1 : Rat)) = N3.frac (-11987517397) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((537768296491 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1087524110379 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P06LogDown + (1 : Rat)) = N3.frac (1087524110379) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-11987517397 : Int) * 549755813888 * (1087524110379 : Int) = (-11987517397 : Int) * 549755813888 * (1087524110379 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P06LogDown - (1 : Rat)) / (q11EdgeS003G010082P06LogDown + (1 : Rat))) = N3.frac (-11987517397) (1087524110379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P06LogDown = ((q11EdgeS003G010082P06LogDown - (1 : Rat)) / (q11EdgeS003G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P06LogDown = N3.frac (-11987517397) (1087524110379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt23 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-11987517397 : Int) * 1087524110379 = (-11987517397 : Int) * 1087524110379 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P06LogDown = q11EdgeS003G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P06LogH0 : Rat := ((42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452 : Rat) / 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685)
def q11EdgeS003G010082P06LogH1 : Rat := ((11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663 : Rat) / 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285)
def q11EdgeS003G010082P06LogH2 : Rat := ((6066559863589873995961543698349685962828688600267034262862861074565789152 : Rat) / 30330166817102856328841341122897831710385183336324510628101184412673834885)
def q11EdgeS003G010082P06LogH3 : Rat := ((732773929919735563670036963803092877446690316715 : Rat) / 5128932772158680512999784149034887757608149621897)
def q11EdgeS003G010082P06LogH4 : Rat := ((481892181569336278876316 : Rat) / 4336598532403996376920017)
def q11EdgeS003G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P06LogP1 : Rat := ((143700573343377655609 : Rat) / 1182708690655635375523641)
def q11EdgeS003G010082P06LogP2 : Rat := ((20649854779215460850728142285533009160881 : Rat) / 1398799846952367412636304767918605752074949896881)
def q11EdgeS003G010082P06LogP3 : Rat := ((2967395971230748937462010760866173225438952647459438093031529 : Rat) / 1654372735478337617936800424885336275111919091072246034260064604327663721)
def q11EdgeS003G010082P06LogP4 : Rat := ((426416502402687609397238292587608078378192556302301648259643746671753067740696161 : Rat) / 1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161)
def q11EdgeS003G010082P06LogP5 : Rat := ((61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049 : Rat) / 2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201)
def q11EdgeS003G010082P06LogP6 : Rat := ((8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841 : Rat) / 2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841)
theorem q11EdgeS003G010082P06LogH6_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 6 0 = q11EdgeS003G010082P06LogH6 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P06LogH5_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 5 1 = q11EdgeS003G010082P06LogH5 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1182708690655635375523641 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH6)) = q11EdgeS003G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 5 0 q11EdgeS003G010082P06LogH6 q11EdgeS003G010082P06LogH5 q11EdgeS003G010082P06LogH6_exact hBridge32
theorem q11EdgeS003G010082P06LogH4_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 4 2 = q11EdgeS003G010082P06LogH4 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH4 = N3.frac (481892181569336278876316) (4336598532403996376920017) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13009795597211989130760051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (1 : Int) * (13009795597211989130760051 : Int) = (143700573343377655609 : Int) * 1182708690655635375523641 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH5) = N3.frac (143700573343377655609) (13009795597211989130760051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13009795597211989130760051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4336598532403996376920017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13009795597211989130760051 + (143700573343377655609 : Int) * 9) * (4336598532403996376920017 : Int) = (481892181569336278876316 : Int) * 9 * 13009795597211989130760051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH5)) = N3.frac (481892181569336278876316) (4336598532403996376920017) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4336598532403996376920017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4336598532403996376920017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (481892181569336278876316 : Int) * 4336598532403996376920017 = (481892181569336278876316 : Int) * 4336598532403996376920017 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH5)) = q11EdgeS003G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 4 1 q11EdgeS003G010082P06LogH5 q11EdgeS003G010082P06LogH4 q11EdgeS003G010082P06LogH5_exact hBridge32
theorem q11EdgeS003G010082P06LogH3_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 3 3 = q11EdgeS003G010082P06LogH3 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH3 = N3.frac (732773929919735563670036963803092877446690316715) (5128932772158680512999784149034887757608149621897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH4 = N3.frac (481892181569336278876316) (4336598532403996376920017) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4336598532403996376920017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (481892181569336278876316 : Int) * (5128932772158680512999784149034887757608149621897 : Int) = (69248182781204670067799655251769216954656444 : Int) * 1182708690655635375523641 * 4336598532403996376920017 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH4) = N3.frac (69248182781204670067799655251769216954656444) (5128932772158680512999784149034887757608149621897) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5128932772158680512999784149034887757608149621897 + (69248182781204670067799655251769216954656444 : Int) * 7) * (5128932772158680512999784149034887757608149621897 : Int) = (732773929919735563670036963803092877446690316715 : Int) * 7 * 5128932772158680512999784149034887757608149621897 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH4)) = N3.frac (732773929919735563670036963803092877446690316715) (5128932772158680512999784149034887757608149621897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (732773929919735563670036963803092877446690316715 : Int) * 5128932772158680512999784149034887757608149621897 = (732773929919735563670036963803092877446690316715 : Int) * 5128932772158680512999784149034887757608149621897 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH4)) = q11EdgeS003G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 3 2 q11EdgeS003G010082P06LogH4 q11EdgeS003G010082P06LogH3 q11EdgeS003G010082P06LogH4_exact hBridge32
theorem q11EdgeS003G010082P06LogH2_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 2 4 = q11EdgeS003G010082P06LogH2 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH2 = N3.frac (6066559863589873995961543698349685962828688600267034262862861074565789152) (30330166817102856328841341122897831710385183336324510628101184412673834885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH3 = N3.frac (732773929919735563670036963803092877446690316715) (5128932772158680512999784149034887757608149621897) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5128932772158680512999784149034887757608149621897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6066033363420571265768268224579566342077036667264902125620236882534766977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (732773929919735563670036963803092877446690316715 : Int) * (6066033363420571265768268224579566342077036667264902125620236882534766977 : Int) = (105300033860546038655094754023924150330386600426427448524838406204435 : Int) * 1182708690655635375523641 * 5128932772158680512999784149034887757608149621897 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH3) = N3.frac (105300033860546038655094754023924150330386600426427448524838406204435) (6066033363420571265768268224579566342077036667264902125620236882534766977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6066033363420571265768268224579566342077036667264902125620236882534766977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30330166817102856328841341122897831710385183336324510628101184412673834885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6066033363420571265768268224579566342077036667264902125620236882534766977 + (105300033860546038655094754023924150330386600426427448524838406204435 : Int) * 5) * (30330166817102856328841341122897831710385183336324510628101184412673834885 : Int) = (6066559863589873995961543698349685962828688600267034262862861074565789152 : Int) * 5 * 6066033363420571265768268224579566342077036667264902125620236882534766977 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH3)) = N3.frac (6066559863589873995961543698349685962828688600267034262862861074565789152) (30330166817102856328841341122897831710385183336324510628101184412673834885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30330166817102856328841341122897831710385183336324510628101184412673834885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30330166817102856328841341122897831710385183336324510628101184412673834885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6066559863589873995961543698349685962828688600267034262862861074565789152 : Int) * 30330166817102856328841341122897831710385183336324510628101184412673834885 = (6066559863589873995961543698349685962828688600267034262862861074565789152 : Int) * 30330166817102856328841341122897831710385183336324510628101184412673834885 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH3)) = q11EdgeS003G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 2 3 q11EdgeS003G010082P06LogH3 q11EdgeS003G010082P06LogH2 q11EdgeS003G010082P06LogH3_exact hBridge32
theorem q11EdgeS003G010082P06LogH1_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 1 5 = q11EdgeS003G010082P06LogH1 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH1 = N3.frac (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663) (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH2 = N3.frac (6066559863589873995961543698349685962828688600267034262862861074565789152) (30330166817102856328841341122897831710385183336324510628101184412673834885) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30330166817102856328841341122897831710385183336324510628101184412673834885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (6066559863589873995961543698349685962828688600267034262862861074565789152 : Int) * (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) = (871768130619787833788619286822376636088461900894431786231623713383626315798247312648764153568 : Int) * 1182708690655635375523641 * 30330166817102856328841341122897831710385183336324510628101184412673834885 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH2) = N3.frac (871768130619787833788619286822376636088461900894431786231623713383626315798247312648764153568) (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 + (871768130619787833788619286822376636088461900894431786231623713383626315798247312648764153568 : Int) * 3) * (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) = (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663 : Int) * 3 * 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH2)) = N3.frac (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663) (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663 : Int) * 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 = (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663 : Int) * 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH2)) = q11EdgeS003G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 1 4 q11EdgeS003G010082P06LogH2 q11EdgeS003G010082P06LogH1 q11EdgeS003G010082P06LogH2_exact hBridge32
theorem q11EdgeS003G010082P06LogH0_exact : hsum (q11EdgeS003G010082P06LogY ^ 2) 0 6 = q11EdgeS003G010082P06LogH0 := by
  have hBridge1 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt2 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge6 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge8 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P06LogH0 = N3.frac (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452) (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P06LogH1 = N3.frac (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663) (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285) := rfl
  have hInt19 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (143700573343377655609 : Int) * (11958122396004859492756474713390554489814411550625833080341334436688316727739714062163314246825663 : Int) * (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) = (1718389044416183253719221326168400657213592403799792430003193774016909700550334741400747229077560141165444731077093767 : Int) * 1182708690655635375523641 * 35871751883622719114768058282311196339534969266174815945665308438924799304271747444551996448016285 := rfl
  have hBridge23 : ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH1) = N3.frac (1718389044416183253719221326168400657213592403799792430003193774016909700550334741400747229077560141165444731077093767) (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 + (1718389044416183253719221326168400657213592403799792430003193774016909700550334741400747229077560141165444731077093767 : Int) * 1) * (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) = (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452 : Int) * 1 * 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH1)) = N3.frac (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452) (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452 : Int) * 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 = (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452 : Int) * 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P06LogY ^ 2) * q11EdgeS003G010082P06LogH1)) = q11EdgeS003G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 0 5 q11EdgeS003G010082P06LogH1 q11EdgeS003G010082P06LogH0 q11EdgeS003G010082P06LogH1_exact hBridge32
theorem q11EdgeS003G010082P06LogP0_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P06LogP0 := by
  have hBridge1 : q11EdgeS003G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P06LogP1_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P06LogP1 := by
  have hBridge1 : q11EdgeS003G010082P06LogP1 = N3.frac (143700573343377655609) (1182708690655635375523641) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (143700573343377655609 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP0 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143700573343377655609 : Int) * 1182708690655635375523641 = (143700573343377655609 : Int) * 1182708690655635375523641 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP0 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 0 q11EdgeS003G010082P06LogP0 q11EdgeS003G010082P06LogP1 q11EdgeS003G010082P06LogP0_exact hBridge19
theorem q11EdgeS003G010082P06LogP2_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P06LogP2 := by
  have hBridge1 : q11EdgeS003G010082P06LogP2 = N3.frac (20649854779215460850728142285533009160881) (1398799846952367412636304767918605752074949896881) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP1 = N3.frac (143700573343377655609) (1182708690655635375523641) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1398799846952367412636304767918605752074949896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143700573343377655609 : Int) * (143700573343377655609 : Int) * (1398799846952367412636304767918605752074949896881 : Int) = (20649854779215460850728142285533009160881 : Int) * 1182708690655635375523641 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP1 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (20649854779215460850728142285533009160881) (1398799846952367412636304767918605752074949896881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398799846952367412636304767918605752074949896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1398799846952367412636304767918605752074949896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20649854779215460850728142285533009160881 : Int) * 1398799846952367412636304767918605752074949896881 = (20649854779215460850728142285533009160881 : Int) * 1398799846952367412636304767918605752074949896881 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP1 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 1 q11EdgeS003G010082P06LogP1 q11EdgeS003G010082P06LogP2 q11EdgeS003G010082P06LogP1_exact hBridge19
theorem q11EdgeS003G010082P06LogP3_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P06LogP3 := by
  have hBridge1 : q11EdgeS003G010082P06LogP3 = N3.frac (2967395971230748937462010760866173225438952647459438093031529) (1654372735478337617936800424885336275111919091072246034260064604327663721) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP2 = N3.frac (20649854779215460850728142285533009160881) (1398799846952367412636304767918605752074949896881) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (1398799846952367412636304767918605752074949896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1654372735478337617936800424885336275111919091072246034260064604327663721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20649854779215460850728142285533009160881 : Int) * (143700573343377655609 : Int) * (1654372735478337617936800424885336275111919091072246034260064604327663721 : Int) = (2967395971230748937462010760866173225438952647459438093031529 : Int) * 1398799846952367412636304767918605752074949896881 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP2 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (2967395971230748937462010760866173225438952647459438093031529) (1654372735478337617936800424885336275111919091072246034260064604327663721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1654372735478337617936800424885336275111919091072246034260064604327663721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1654372735478337617936800424885336275111919091072246034260064604327663721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2967395971230748937462010760866173225438952647459438093031529 : Int) * 1654372735478337617936800424885336275111919091072246034260064604327663721 = (2967395971230748937462010760866173225438952647459438093031529 : Int) * 1654372735478337617936800424885336275111919091072246034260064604327663721 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP2 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 2 q11EdgeS003G010082P06LogP2 q11EdgeS003G010082P06LogP3 q11EdgeS003G010082P06LogP2_exact hBridge19
theorem q11EdgeS003G010082P06LogP4_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P06LogP4 := by
  have hBridge1 : q11EdgeS003G010082P06LogP4 = N3.frac (426416502402687609397238292587608078378192556302301648259643746671753067740696161) (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP3 = N3.frac (2967395971230748937462010760866173225438952647459438093031529) (1654372735478337617936800424885336275111919091072246034260064604327663721) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (1654372735478337617936800424885336275111919091072246034260064604327663721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2967395971230748937462010760866173225438952647459438093031529 : Int) * (143700573343377655609 : Int) * (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 : Int) = (426416502402687609397238292587608078378192556302301648259643746671753067740696161 : Int) * 1654372735478337617936800424885336275111919091072246034260064604327663721 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP3 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (426416502402687609397238292587608078378192556302301648259643746671753067740696161) (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426416502402687609397238292587608078378192556302301648259643746671753067740696161 : Int) * 1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 = (426416502402687609397238292587608078378192556302301648259643746671753067740696161 : Int) * 1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP3 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 3 q11EdgeS003G010082P06LogP3 q11EdgeS003G010082P06LogP4 q11EdgeS003G010082P06LogP3_exact hBridge19
theorem q11EdgeS003G010082P06LogP5_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P06LogP5 := by
  have hBridge1 : q11EdgeS003G010082P06LogP5 = N3.frac (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049) (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP4 = N3.frac (426416502402687609397238292587608078378192556302301648259643746671753067740696161) (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (426416502402687609397238292587608078378192556302301648259643746671753067740696161 : Int) * (143700573343377655609 : Int) * (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 : Int) = (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049 : Int) * 1956641011833966497169166815398792527610998323609535415218107733032261780233004406066472533528161 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP4 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049) (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049 : Int) * 2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 = (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049 : Int) * 2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP4 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 4 q11EdgeS003G010082P06LogP4 q11EdgeS003G010082P06LogP5 q11EdgeS003G010082P06LogP4_exact hBridge19
theorem q11EdgeS003G010082P06LogP6_exact : (q11EdgeS003G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P06LogP6 := by
  have hBridge1 : q11EdgeS003G010082P06LogP6 = N3.frac (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841) (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841) := rfl
  have hBridge2 : q11EdgeS003G010082P06LogP5 = N3.frac (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049) (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201) := rfl
  have hBridge3 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hInt4 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge8 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge10 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge9.trans hBridge8
  have hInt11 : (2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61276295878343985118407714237997336070230045243388790927614337042730763406529518617554267085766417049 : Int) * (143700573343377655609 : Int) * (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 : Int) = (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841 : Int) * 2314136329189268077929553510818470911908295450678103560416074139918981562533676526677085805061107029063079654224594754201 * 1182708690655635375523641 := rfl
  have hBridge15 : (q11EdgeS003G010082P06LogP5 * (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841) (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841 : Int) * 2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 = (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841 : Int) * 2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 := rfl
  have hBridge19 : (q11EdgeS003G010082P06LogP5 * (q11EdgeS003G010082P06LogY ^ 2)) = q11EdgeS003G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06LogY ^ 2) 5 q11EdgeS003G010082P06LogP5 q11EdgeS003G010082P06LogP6 q11EdgeS003G010082P06LogP5_exact hBridge19
def q11EdgeS003G010082P06LogPositive : QI := ⟨((92235387145 : Rat) / 137438953472), ((368941548581 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P06LogPositive_exact : logPos q11EdgeS003G010082P06LogArgument q11EdgeS003G010082P06LogK = q11EdgeS003G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P06LogArgument q11EdgeS003G010082P06LogK q11EdgeS003G010082P06LogDown q11EdgeS003G010082P06LogUp q11EdgeS003G010082P06LogY q11EdgeS003G010082P06LogH0 q11EdgeS003G010082P06LogP6 q11EdgeS003G010082P06LogPositive
    q11EdgeS003G010082P06LogDown_exact q11EdgeS003G010082P06LogUp_exact q11EdgeS003G010082P06LogY_exact q11EdgeS003G010082P06LogH0_exact q11EdgeS003G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06LogDown = N3.frac (537768296491) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082P06LogUp = N3.frac (1075536592983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P06LogY = N3.frac (-11987517397) (1087524110379) := rfl
  have hBridge7 : q11EdgeS003G010082P06LogH0 = N3.frac (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452) (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685) := rfl
  have hBridge8 : q11EdgeS003G010082P06LogP6 = N3.frac (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841) (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (537768296491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537768296490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1087524110379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087524110378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-11987517397 : Int) * 1 < (0 : Int) * 1087524110379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11987517396 rfl
  have hBridge16 : q11EdgeS003G010082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082P06LogY) = N3.frac (11987517397) (1087524110379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-11987517397) (1087524110379))
  have hInt18 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-11987517397 : Int) * (42427551090847664278628866919664801785642630188169031733391362425622012222817953323821307173349373092964292438848647587452 : Int) * (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) = (-508601006813642703016878997505879612813947694205513651480674022886675990067176855833241894259806504710953153910493721604502928902444 : Int) * 1087524110379 * 42425832701803248095375147698338633384985416595765231940961359231847995313117402989079906426120295532823126994117570493685 := rfl
  have hBridge22 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0) = N3.frac (-508601006813642703016878997505879612813947694205513651480674022886675990067176855833241894259806504710953153910493721604502928902444) (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-508601006813642703016878997505879612813947694205513651480674022886675990067176855833241894259806504710953153910493721604502928902444 : Int) * (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) = (-1017202013627285406033757995011759225627895388411027302961348045773351980134353711666483788519613009421906307820987443209005857804888 : Int) * 1 * 46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) = N3.frac (-1017202013627285406033757995011759225627895388411027302961348045773351980134353711666483788519613009421906307820987443209005857804888) (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2976498187216068899496255411111143371747183490233605362806725342846605228203384440726667616555738367551322847256017057225016320703563642321000944920501963739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11987517397 : Int) * (8805438850076479775727848466845700751829560870273779631064226591288795659275379360673668744570777179342973896269388077841 : Int) * (2976498187216068899496255411111143371747183490233605362806725342846605228203384440726667616555738367551322847256017057225016320703563642321000944920501963739 : Int) = (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 1087524110379 * 2736949147894077651707786028866884125269309575818541653822735071177216141191775070821174589604742830107118558176534701079969315801426482059565841 := rfl
  have hBridge32 : ((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) = N3.frac (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877) (2976498187216068899496255411111143371747183490233605362806725342846605228203384440726667616555738367551322847256017057225016320703563642321000944920501963739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1087524110379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-11987517397 : Int) * (-11987517397 : Int) * (1182708690655635375523641 : Int) = (143700573343377655609 : Int) * 1087524110379 * 1087524110379 := rfl
  have hBridge37 : (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) = N3.frac (143700573343377655609) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082P06LogY ^ 2) = (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogY) := pow_two q11EdgeS003G010082P06LogY
  have hBridge39 : (q11EdgeS003G010082P06LogY ^ 2) = N3.frac (143700573343377655609) (1182708690655635375523641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1182708690655635375523641 - (143700573343377655609 : Int) * 1) * (1182708690655635375523641 : Int) = (1182564990082291997868032 : Int) * 1 * 1182708690655635375523641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2)) = N3.frac (1182564990082291997868032) (1182708690655635375523641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2976498187216068899496255411111143371747183490233605362806725342846605228203384440726667616555738367551322847256017057225016320703563642321000944920501963739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1182708690655635375523641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2976136538993275031314939462314670582930219486306003437651226776376658764695987318710128494141355537118067348075465922744770572308061477535078577680288841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1182564990082291997868032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 1182708690655635375523641 * (2976136538993275031314939462314670582930219486306003437651226776376658764695987318710128494141355537118067348075465922744770572308061477535078577680288841728 : Int) = (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 2976498187216068899496255411111143371747183490233605362806725342846605228203384440726667616555738367551322847256017057225016320703563642321000944920501963739 * (1182564990082291997868032 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))) = N3.frac (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877) (2976136538993275031314939462314670582930219486306003437651226776376658764695987318710128494141355537118067348075465922744770572308061477535078577680288841728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2976136538993275031314939462314670582930219486306003437651226776376658764695987318710128494141355537118067348075465922744770572308061477535078577680288841728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * (1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 : Int) = (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 1 * 2976136538993275031314939462314670582930219486306003437651226776376658764695987318710128494141355537118067348075465922744770572308061477535078577680288841728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2)))) = N3.frac (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877) (1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G010082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G010082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1075536592983 : Int) * 549755813888 - (537768296491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075536592982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (537768296491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1075536592982 : Int) = (1 : Int) * 1099511627776 * (537768296491 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) / q11EdgeS003G010082P06LogDown) = N3.frac (1) (1075536592982) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1017202013627285406033757995011759225627895388411027302961348045773351980134353711666483788519613009421906307820987443209005857804888 : Int) * 1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 - (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615) * (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) = (-1804361233735257323775352892161169241528567931298510492557672604974074704752056827553033077289422035685556125995836559124618732470432647136237055450916303859 : Int) * 46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 * 1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) = N3.frac (-1804361233735257323775352892161169241528567931298510492557672604974074704752056827553033077289422035685556125995836559124618732470432647136237055450916303859) (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1804361233735257323775352892161169241528567931298510492557672604974074704752056827553033077289422035685556125995836559124618732470432647136237055450916303859 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) * (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Int) = (5238094965724168446957101399674661140453939074202867579033479223036565413401140296109403936863229618021534426283201281958560793336080223582544119761558439286827673639414909 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogK : Rat) * L2.lo)) = N3.frac (5238094965724168446957101399674661140453939074202867579033479223036565413401140296109403936863229618021534426283201281958560793336080223582544119761558439286827673639414909) (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1017202013627285406033757995011759225627895388411027302961348045773351980134353711666483788519613009421906307820987443209005857804888 : Int) * 1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 + (105555351403511476092056241833692615477212840511277393480326657887424446616741694499850341715357340735184488611246162981663377699877 : Int) * 46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615) * (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) = (-1804361233735257323775341281072514855266197805111908786369970111561618464238773991620665460600294194099161142458247869817137862176685410058309072479369317389 : Int) * 46139115966116863374015483644901451728292894599198286525332597648630129907052565234881960687811039687770038978634651217277599462456615 * 1488068269496637515657469731157335291465109743153001718825613388188329382347993659355064247070677768559033674037732961372385286154030738767539288840144420864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) = N3.frac (-1804361233735257323775341281072514855266197805111908786369970111561618464238773991620665460600294194099161142458247869817137862176685410058309072479369317389) (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1075536592982 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1804361233735257323775341281072514855266197805111908786369970111561618464238773991620665460600294194099161142458247869817137862176685410058309072479369317389 : Int) * 1075536592982 + (1 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) * (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) = (-1804361233659161582025265106107204115380447553982587572848281150878530726988114315274672902224591955542550807244143408281695531407825040197967949441725910029 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 * 1075536592982 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) / q11EdgeS003G010082P06LogDown)) = N3.frac (-1804361233659161582025265106107204115380447553982587572848281150878530726988114315274672902224591955542550807244143408281695531407825040197967949441725910029) (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1804361233659161582025265106107204115380447553982587572848281150878530726988114315274672902224591955542550807244143408281695531407825040197967949441725910029 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520) * (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Int) = (5238094965731425502414400779106984614337499370502761564852339514514623186256837093349538966760344346129705303009407148592326019045488308434166729543554411392065125277275011 : Int) * 81843754822315063361160835213653441030581035873415094535408736350358116029139651264528533588887277270746852072075312875481190738471690632214660886207943147520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) / q11EdgeS003G010082P06LogDown)) + ((q11EdgeS003G010082P06LogK : Rat) * L2.hi)) = N3.frac (5238094965731425502414400779106984614337499370502761564852339514514623186256837093349538966760344346129705303009407148592326019045488308434166729543554411392065125277275011) (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (737883097160 : Int) * 7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 ≤ (5238094965724168446957101399674661140453939074202867579033479223036565413401140296109403936863229618021534426283201281958560793336080223582544119761558439286827673639414909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6586438694153945264482193190374827003347700683792654579700622176144614725941388989914557160227667905692367617262791005633257596600556954288597986049643998476372666832912384 rfl
  have hInt115 : (5238094965724168446957101399674661140453939074202867579033479223036565413401140296109403936863229618021534426283201281958560793336080223582544119761558439286827673639414909 : Int) * 1099511627776 < ((737883097160 : Int)+1) * 7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218789999075259233919528307509297850795540804989760289169992481291576454205748772587019605680313706584363117760260530495853763803618864365906874466708001523627333167087615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogK : Rat) * L2.lo))) = N3.frac (737883097160) 1099511627776 := root129_rdn_cert (737883097160 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((737883097162 : Int)-1) * 7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 < (5238094965731425502414400779106984614337499370502761564852339514514623186256837093349538966760344346129705303009407148592326019045488308434166729543554411392065125277275011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6760426859640685506669109291979107820145765398937979074999130338244877034004942307628020902358307968603283181211708433079473968858684251881744913238412023818010686218305535 rfl
  have hInt119 : (5238094965731425502414400779106984614337499370502761564852339514514623186256837093349538966760344346129705303009407148592326019045488308434166729543554411392065125277275011 : Int) * 1099511627776 ≤ (737883097162 : Int) * 7805228693229204498401721497884124854143241488782414868870614657436191180147137762501576765907981612276730735023051536129111360404175818654504860516352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1044801833588518991732612205905017033997476089844435793871484319191314146142195454873555863549673643673447553811343103049637391545491566772759947277939976181989313781694464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) / q11EdgeS003G010082P06LogDown)) + ((q11EdgeS003G010082P06LogK : Rat) * L2.hi))) = N3.frac (737883097162) 1099511627776 := root129_rup_cert (737883097162 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082P06LogPositive.lo = N3.frac (92235387145) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G010082P06LogPositive.hi = N3.frac (368941548581) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (737883097160 : Int) * 137438953472 = (92235387145 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogK : Rat) * L2.lo))) = q11EdgeS003G010082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (737883097162 : Int) * 549755813888 = (368941548581 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082P06LogY * q11EdgeS003G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P06LogY) * q11EdgeS003G010082P06LogP6) / ((1 : Rat) - (q11EdgeS003G010082P06LogY ^ 2))))) + ((q11EdgeS003G010082P06LogUp - q11EdgeS003G010082P06LogDown) / q11EdgeS003G010082P06LogDown)) + ((q11EdgeS003G010082P06LogK : Rat) * L2.hi))) = q11EdgeS003G010082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082P06LogValue : QI := ⟨((92235387145 : Rat) / 137438953472), ((368941548581 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P06LogValue_exact : logI q11EdgeS003G010082P06LogArgument = q11EdgeS003G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P06LogArgument q11EdgeS003G010082P06LogK q11EdgeS003G010082P06LogPositive q11EdgeS003G010082P06LogValue q11EdgeS003G010082P06LogK_exact q11EdgeS003G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06LogArgument = N3.frac (195390980359226653257228569296685515843681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (195390980359226653257228569296685515843681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195390980359226653257228569296685515843680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P06LogPositive.lo = N3.frac (92235387145) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G010082P06LogPositive.hi = N3.frac (368941548581) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G010082P06LogValue.lo = N3.frac (92235387145) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G010082P06LogValue.hi = N3.frac (368941548581) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (92235387145 : Int) * 137438953472 = (92235387145 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G010082P06LogPositive.lo = q11EdgeS003G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (368941548581 : Int) * 549755813888 = (368941548581 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G010082P06LogPositive.hi = q11EdgeS003G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P06AtanMagnitude : Rat := ((435442920308793100209 : Rat) / 76029228012500000000)
def q11EdgeS003G010082P06AtanReduced : Rat := ((76029228012500000000 : Rat) / 435442920308793100209)
def q11EdgeS003G010082P06AtanRatio : Rat := ((-131326008258793100209 : Rat) / 1817800909247672400836)
def q11EdgeS003G010082P06AtanDown : Rat := ((-9929200193 : Rat) / 137438953472)
def q11EdgeS003G010082P06AtanUp : Rat := ((-79433601543 : Rat) / 1099511627776)
def q11EdgeS003G010082P06AtanIndex : Nat := 1
theorem q11EdgeS003G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P06AtanArgument = q11EdgeS003G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P06AtanArgument = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (435442920308793100209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435442920308793100209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P06AtanMagnitude = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (435442920308793100209 : Int) * 76029228012500000000 = (435442920308793100209 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082P06AtanArgument = q11EdgeS003G010082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P06AtanMagnitude = q11EdgeS003G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P06AtanMagnitude = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (435442920308793100209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359413692296293100208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (435442920308793100209 : Int) = (76029228012500000000 : Int) * 1 * (435442920308793100209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P06AtanMagnitude) = N3.frac (76029228012500000000) (435442920308793100209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P06AtanReduced = N3.frac (76029228012500000000) (435442920308793100209) := rfl
  have hInt14 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 435442920308793100209 = (76029228012500000000 : Int) * 435442920308793100209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P06AtanMagnitude) = q11EdgeS003G010082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P06AtanIndex_exact : atIdx q11EdgeS003G010082P06AtanReduced = q11EdgeS003G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P06AtanReduced = N3.frac (76029228012500000000) (435442920308793100209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (435442920308793100209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435442920308793100208 rfl
  have hInt12 : (1 : Int) * 435442920308793100209 ≤ (76029228012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172790903791206899791 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (435442920308793100209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435442920308793100208 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (76029228012500000000 : Int) * 8 < (3 : Int) * 435442920308793100209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698094936826379300626 rfl
  have hBridge25 : q11EdgeS003G010082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P06AtanIndex]
theorem q11EdgeS003G010082P06AtanRatio_exact : (q11EdgeS003G010082P06AtanReduced - (q11EdgeS003G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P06AtanReduced * ((q11EdgeS003G010082P06AtanIndex : Rat) / 4)) = q11EdgeS003G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P06AtanReduced = N3.frac (76029228012500000000) (435442920308793100209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1741771681235172400836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 4 - (1 : Int) * 435442920308793100209) * (1741771681235172400836 : Int) = (-131326008258793100209 : Int) * 435442920308793100209 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P06AtanReduced - ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-131326008258793100209) (1741771681235172400836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (1 : Int) * (435442920308793100209 : Int) = (19007307003125000000 : Int) * 435442920308793100209 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P06AtanReduced * ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (19007307003125000000) (435442920308793100209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 435442920308793100209 + (19007307003125000000 : Int) * 1) * (435442920308793100209 : Int) = (454450227311918100209 : Int) * 1 * 435442920308793100209 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P06AtanReduced * ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (454450227311918100209) (435442920308793100209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1741771681235172400836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (435442920308793100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1817800909247672400836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454450227311918100209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-131326008258793100209 : Int) * 435442920308793100209 * (1817800909247672400836 : Int) = (-131326008258793100209 : Int) * 1741771681235172400836 * (454450227311918100209 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P06AtanReduced - ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P06AtanReduced * ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-131326008258793100209) (1817800909247672400836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P06AtanRatio = N3.frac (-131326008258793100209) (1817800909247672400836) := rfl
  have hInt35 : (1817800909247672400836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1817800909247672400836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-131326008258793100209 : Int) * 1817800909247672400836 = (-131326008258793100209 : Int) * 1817800909247672400836 := rfl
  have hBridge38 : ((q11EdgeS003G010082P06AtanReduced - ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P06AtanReduced * ((q11EdgeS003G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P06AtanDown_exact : rdn q11EdgeS003G010082P06AtanRatio = q11EdgeS003G010082P06AtanDown := by
  have hBridge1 : q11EdgeS003G010082P06AtanRatio = N3.frac (-131326008258793100209) (1817800909247672400836) := rfl
  have hInt2 : 0 < (1817800909247672400836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79433601544 : Int) * 1817800909247672400836 ≤ (-131326008258793100209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1550493221457600685600 rfl
  have hInt4 : (-131326008258793100209 : Int) * 1099511627776 < ((-79433601544 : Int)+1) * 1817800909247672400836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267307687790071715235 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P06AtanRatio) = N3.frac (-79433601544) 1099511627776 := root129_rdn_cert (-79433601544 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79433601544 : Int) * 137438953472 = (-9929200193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P06AtanRatio) = q11EdgeS003G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P06AtanUp_exact : rup q11EdgeS003G010082P06AtanRatio = q11EdgeS003G010082P06AtanUp := by
  have hBridge1 : q11EdgeS003G010082P06AtanRatio = N3.frac (-131326008258793100209) (1817800909247672400836) := rfl
  have hInt2 : 0 < (1817800909247672400836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79433601543 : Int)-1) * 1817800909247672400836 < (-131326008258793100209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1550493221457600685599 rfl
  have hInt4 : (-131326008258793100209 : Int) * 1099511627776 ≤ (-79433601543 : Int) * 1817800909247672400836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267307687790071715236 rfl
  have hBridge5 : (rup q11EdgeS003G010082P06AtanRatio) = N3.frac (-79433601543) 1099511627776 := root129_rup_cert (-79433601543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P06AtanUp = N3.frac (-79433601543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79433601543 : Int) * 1099511627776 = (-79433601543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P06AtanRatio) = q11EdgeS003G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P06AtanH0 : Rat := ((756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367 : Rat) / (315 * 2 ^ 370))
def q11EdgeS003G010082P06AtanH1 : Rat := ((13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057 : Rat) / (315 * 2 ^ 296))
def q11EdgeS003G010082P06AtanH2 : Rat := ((423042560480901523478229360249782224160195903585521298177711400204527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS003G010082P06AtanH3 : Rat := ((3198326919425319301530274608321442134809412125 : Rat) / (63 * 2 ^ 148))
def q11EdgeS003G010082P06AtanH4 : Rat := ((18808802190728213478853 : Rat) / (9 * 2 ^ 74))
def q11EdgeS003G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P06AtanP1 : Rat := ((98589016472671237249 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G010082P06AtanP2 : Rat := ((9719794169048640567181012490500445088001 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G010082P06AtanP3 : Rat := ((958264947443310265345894713473090506813420235946617354149249 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G010082P06AtanP4 : Rat := ((94474398688671953163528081850140478705890436379720640796359105551084328634176001 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G010082P06AtanP5 : Rat := ((9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G010082P06AtanP6 : Rat := ((918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G010082P06AtanH6_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 6 0 = q11EdgeS003G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P06AtanH5_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 5 1 = q11EdgeS003G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-98589016472671237249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH6)) = q11EdgeS003G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 5 0 q11EdgeS003G010082P06AtanH6 q11EdgeS003G010082P06AtanH5 q11EdgeS003G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a4d7205b61886f9 : q11EdgeS003G010082P06AtanH4 = N3.frac (18808802190728213478853) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanH4_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 4 2 = q11EdgeS003G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH4 = N3.frac (18808802190728213478853) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6a4d7205b61886f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-98589016472671237249 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-8962637861151930659 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH5) = N3.frac (-8962637861151930659) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-8962637861151930659 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18808802190728213478853 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH5)) = N3.frac (18808802190728213478853) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18808802190728213478853 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18808802190728213478853 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH5)) = q11EdgeS003G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 4 1 q11EdgeS003G010082P06AtanH5 q11EdgeS003G010082P06AtanH4 q11EdgeS003G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1773eed04cb24498 : q11EdgeS003G010082P06AtanH3 = N3.frac (3198326919425319301530274608321442134809412125) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanH3_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 3 3 = q11EdgeS003G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH3 = N3.frac (3198326919425319301530274608321442134809412125) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1773eed04cb24498
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH4 = N3.frac (18808802190728213478853) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_6a4d7205b61886f9
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-98589016472671237249 : Int) * (18808802190728213478853 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-1854341309012918692981260419988846007395397 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH4) = N3.frac (-1854341309012918692981260419988846007395397) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-1854341309012918692981260419988846007395397 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3198326919425319301530274608321442134809412125 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH4)) = N3.frac (3198326919425319301530274608321442134809412125) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3198326919425319301530274608321442134809412125 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3198326919425319301530274608321442134809412125 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH4)) = q11EdgeS003G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 3 2 q11EdgeS003G010082P06AtanH4 q11EdgeS003G010082P06AtanH3 q11EdgeS003G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_624cfa0f5c18b7f1 : q11EdgeS003G010082P06AtanH2 = N3.frac (423042560480901523478229360249782224160195903585521298177711400204527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanH2_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 2 4 = q11EdgeS003G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH2 = N3.frac (423042560480901523478229360249782224160195903585521298177711400204527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_624cfa0f5c18b7f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH3 = N3.frac (3198326919425319301530274608321442134809412125) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1773eed04cb24498
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-98589016472671237249 : Int) * (3198326919425319301530274608321442134809412125 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-315319905344210657555225474155391789917824213898543679934092244125 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH3) = N3.frac (-315319905344210657555225474155391789917824213898543679934092244125) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-315319905344210657555225474155391789917824213898543679934092244125 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (423042560480901523478229360249782224160195903585521298177711400204527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH3)) = N3.frac (423042560480901523478229360249782224160195903585521298177711400204527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (423042560480901523478229360249782224160195903585521298177711400204527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (423042560480901523478229360249782224160195903585521298177711400204527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH3)) = q11EdgeS003G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 2 3 q11EdgeS003G010082P06AtanH3 q11EdgeS003G010082P06AtanH2 q11EdgeS003G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_322bd7fc38f5e18b : q11EdgeS003G010082P06AtanH1 = N3.frac (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057) (((315 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanH1_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 1 5 = q11EdgeS003G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH1 = N3.frac (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_322bd7fc38f5e18b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH2 = N3.frac (423042560480901523478229360249782224160195903585521298177711400204527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_624cfa0f5c18b7f1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-98589016472671237249 : Int) * (423042560480901523478229360249782224160195903585521298177711400204527 : Int) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (-41707349963892618464112165586719237319307444078334274360373027370446012285357968740826223 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH2) = N3.frac (-41707349963892618464112165586719237319307444078334274360373027370446012285357968740826223) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 296 : Nat) : Int) + (-41707349963892618464112165586719237319307444078334274360373027370446012285357968740826223 : Int) * 3) * (((315 * 2 ^ 296 : Nat) : Int) : Int) = (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057 : Int) * 3 * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH2)) = N3.frac (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057) (((315 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057 : Int) * ((315 * 2 ^ 296 : Nat) : Int) = (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057 : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH2)) = q11EdgeS003G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 1 4 q11EdgeS003G010082P06AtanH2 q11EdgeS003G010082P06AtanH1 q11EdgeS003G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_035e0ec5171a4674 : q11EdgeS003G010082P06AtanH0 = N3.frac (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367) (((315 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanH0_exact : hsum (-q11EdgeS003G010082P06AtanDown ^ 2) 0 6 = q11EdgeS003G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge8 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (-98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P06AtanH0 = N3.frac (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_035e0ec5171a4674
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P06AtanH1 = N3.frac (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057) (((315 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_322bd7fc38f5e18b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-98589016472671237249 : Int) * (13326341244731172322672562664599824944580953889354372370439298671517681267411539165587719057 : Int) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (-1313830876497239667968184367457100024040374246316712780020947781898439679473840954627796924571846162912005554193 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH1) = N3.frac (-1313830876497239667968184367457100024040374246316712780020947781898439679473840954627796924571846162912005554193) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 370 : Nat) : Int) + (-1313830876497239667968184367457100024040374246316712780020947781898439679473840954627796924571846162912005554193 : Int) * 1) * (((315 * 2 ^ 370 : Nat) : Int) : Int) = (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367 : Int) * 1 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH1)) = N3.frac (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367) (((315 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367 : Int) * ((315 * 2 ^ 370 : Nat) : Int) = (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367 : Int) * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P06AtanDown ^ 2)) * q11EdgeS003G010082P06AtanH1)) = q11EdgeS003G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P06AtanDown ^ 2) 0 5 q11EdgeS003G010082P06AtanH1 q11EdgeS003G010082P06AtanH0 q11EdgeS003G010082P06AtanH1_exact hBridge33
theorem q11EdgeS003G010082P06AtanP0_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b46c4b297cb4862 : q11EdgeS003G010082P06AtanP1 = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP1_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP1 = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b46c4b297cb4862
  have hBridge2 : q11EdgeS003G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP0 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98589016472671237249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (98589016472671237249 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP0 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 0 q11EdgeS003G010082P06AtanP0 q11EdgeS003G010082P06AtanP1 q11EdgeS003G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83231a9b5a4b3fe9 : q11EdgeS003G010082P06AtanP2 = N3.frac (9719794169048640567181012490500445088001) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP2_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP2 = N3.frac (9719794169048640567181012490500445088001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_83231a9b5a4b3fe9
  have hBridge2 : q11EdgeS003G010082P06AtanP1 = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b46c4b297cb4862
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98589016472671237249 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9719794169048640567181012490500445088001 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP1 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (9719794169048640567181012490500445088001) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9719794169048640567181012490500445088001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9719794169048640567181012490500445088001 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP1 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 1 q11EdgeS003G010082P06AtanP1 q11EdgeS003G010082P06AtanP2 q11EdgeS003G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cd0c922369ff0405 : q11EdgeS003G010082P06AtanP3 = N3.frac (958264947443310265345894713473090506813420235946617354149249) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP3_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP3 = N3.frac (958264947443310265345894713473090506813420235946617354149249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cd0c922369ff0405
  have hBridge2 : q11EdgeS003G010082P06AtanP2 = N3.frac (9719794169048640567181012490500445088001) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_83231a9b5a4b3fe9
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9719794169048640567181012490500445088001 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (958264947443310265345894713473090506813420235946617354149249 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP2 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (958264947443310265345894713473090506813420235946617354149249) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (958264947443310265345894713473090506813420235946617354149249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (958264947443310265345894713473090506813420235946617354149249 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP2 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 2 q11EdgeS003G010082P06AtanP2 q11EdgeS003G010082P06AtanP3 q11EdgeS003G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3cda96dd6089e9e4 : q11EdgeS003G010082P06AtanP4 = N3.frac (94474398688671953163528081850140478705890436379720640796359105551084328634176001) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP4_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP4 = N3.frac (94474398688671953163528081850140478705890436379720640796359105551084328634176001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3cda96dd6089e9e4
  have hBridge2 : q11EdgeS003G010082P06AtanP3 = N3.frac (958264947443310265345894713473090506813420235946617354149249) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cd0c922369ff0405
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (958264947443310265345894713473090506813420235946617354149249 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (94474398688671953163528081850140478705890436379720640796359105551084328634176001 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP3 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (94474398688671953163528081850140478705890436379720640796359105551084328634176001) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94474398688671953163528081850140478705890436379720640796359105551084328634176001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (94474398688671953163528081850140478705890436379720640796359105551084328634176001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP3 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 3 q11EdgeS003G010082P06AtanP3 q11EdgeS003G010082P06AtanP4 q11EdgeS003G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_983bb1e63ec76c6a : q11EdgeS003G010082P06AtanP5 = N3.frac (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP5_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP5 = N3.frac (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_983bb1e63ec76c6a
  have hBridge2 : q11EdgeS003G010082P06AtanP4 = N3.frac (94474398688671953163528081850140478705890436379720640796359105551084328634176001) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3cda96dd6089e9e4
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94474398688671953163528081850140478705890436379720640796359105551084328634176001 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP4 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP4 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 4 q11EdgeS003G010082P06AtanP4 q11EdgeS003G010082P06AtanP5 q11EdgeS003G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19fee3dcd9f3560b : q11EdgeS003G010082P06AtanP6 = N3.frac (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanP6_exact : (q11EdgeS003G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P06AtanP6 = N3.frac (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_19fee3dcd9f3560b
  have hBridge2 : q11EdgeS003G010082P06AtanP5 = N3.frac (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_983bb1e63ec76c6a
  have hBridge3 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9929200193 : Int) * (-9929200193 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (98589016472671237249 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P06AtanDown ^ 2) = (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanDown) := pow_two q11EdgeS003G010082P06AtanDown
  have hBridge10 : (q11EdgeS003G010082P06AtanDown ^ 2) = N3.frac (98589016472671237249) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9314138048563189125720195940463007327444332600857631278841576257119704768402049498455504698293061249 : Int) * (98589016472671237249 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P06AtanP5 * (q11EdgeS003G010082P06AtanDown ^ 2)) = N3.frac (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P06AtanP5 * (q11EdgeS003G010082P06AtanDown ^ 2)) = q11EdgeS003G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P06AtanDown ^ 2) 5 q11EdgeS003G010082P06AtanP5 q11EdgeS003G010082P06AtanP6 q11EdgeS003G010082P06AtanP5_exact hBridge19
def q11EdgeS003G010082P06AtanSeries : QI := ⟨((-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347 : Rat) / (4095 * 2 ^ 481)), ((-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317 : Rat) / (4095 * 2 ^ 481))⟩
def q11EdgeS003G010082P06AtanShifted : QI := ⟨((421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293 : Rat) / (390529632568359375 * 2 ^ 481)), ((421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G010082P06AtanPositive : QI := ⟨((3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Rat) / (390529632568359375 * 2 ^ 481)), ((3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Rat) / (390529632568359375 * 2 ^ 481))⟩
def q11EdgeS003G010082P06AtanValue : QI := ⟨((768523887683 : Rat) / 549755813888), ((192130971921 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e0fed0bb8480e699 : q11EdgeS003G010082P06AtanSeries.lo = N3.frac (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b97ea6ed5093a52 : q11EdgeS003G010082P06AtanSeries.hi = N3.frac (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317) (((4095 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanSeries_exact : atser q11EdgeS003G010082P06AtanRatio = q11EdgeS003G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P06AtanRatio q11EdgeS003G010082P06AtanDown q11EdgeS003G010082P06AtanUp q11EdgeS003G010082P06AtanH0 q11EdgeS003G010082P06AtanP6 q11EdgeS003G010082P06AtanSeries
    q11EdgeS003G010082P06AtanDown_exact q11EdgeS003G010082P06AtanUp_exact q11EdgeS003G010082P06AtanH0_exact q11EdgeS003G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06AtanDown = N3.frac (-9929200193) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G010082P06AtanUp = N3.frac (-79433601543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P06AtanH0 = N3.frac (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367) (((315 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_035e0ec5171a4674
  have hBridge7 : q11EdgeS003G010082P06AtanP6 = N3.frac (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_19fee3dcd9f3560b
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9929200193 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9929200192 rfl
  have hBridge11 : q11EdgeS003G010082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-9929200193 : Int) * (756232064623030406320062676932911451526259788729550944715322827995530903461494258569022951994419146687068940304367 : Int) * (((315 * 2 ^ 407 : Nat) : Int) : Int) = (-7508779562007781982678034751574361032546448838821596465070715753790531249787333160251934598764416326208140232674426295142831 : Int) * 137438953472 * ((315 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) = N3.frac (-7508779562007781982678034751574361032546448838821596465070715753790531249787333160251934598764416326208140232674426295142831) (((315 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P06AtanDown) = N3.frac (9929200193) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9929200193) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9929200193 : Int) * (918271709498530185049003459908790100178883361273740187492255278151884652241419350414223465090393108483554702956567264001 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) = N3.frac (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat)) = N3.frac (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-7508779562007781982678034751574361032546448838821596465070715753790531249787333160251934598764416326208140232674426295142831 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) - (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat))) = N3.frac (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-7508779562007781982678034751574361032546448838821596465070715753790531249787333160251934598764416326208140232674426295142831 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (9117703635179245846604890868584026425092658005283709795479957293830961772349238896726842259520660015200781293922405348336211152193 : Int) * ((315 * 2 ^ 407 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-1843878864405869680101309797725121142832624346044122936077581983646490065083610268020985890118994356471665666075071040018495633411575277349032554757 : Int) * ((315 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) + (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat))) = N3.frac (-1843878864405869680101309797725121142832624346044122936077581983646490065083610268020985890118994356471665666075071040018495633411575277349032554757) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79433601543 : Int) * 137438953472 - (-9929200193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G010082P06AtanUp - q11EdgeS003G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-1843878864405869680101309797725121142832624346044122936077581983646490065083610268020985890118994356471665666075071040018495633411575277349032554757 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 481 : Nat) : Int)) * (((4095 * 2 ^ 481 : Nat) : Int) : Int) = (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) + (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P06AtanUp - q11EdgeS003G010082P06AtanDown)) = N3.frac (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317) (((4095 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P06AtanSeries.lo = N3.frac (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0fed0bb8480e699
  have hBridge53 : q11EdgeS003G010082P06AtanSeries.hi = N3.frac (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b97ea6ed5093a52
  have hInt54 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) - (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat))) = q11EdgeS003G010082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) = (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P06AtanDown * q11EdgeS003G010082P06AtanH0) + (((-q11EdgeS003G010082P06AtanDown) * q11EdgeS003G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P06AtanUp - q11EdgeS003G010082P06AtanDown)) = q11EdgeS003G010082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3ee8c92f10b1a1c0 : q11EdgeS003G010082P06AtanShifted.lo = N3.frac (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32adea5afb1d55f4 : q11EdgeS003G010082P06AtanShifted.hi = N3.frac (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanShifted_exact : atanS q11EdgeS003G010082P06AtanReduced = q11EdgeS003G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P06AtanReduced q11EdgeS003G010082P06AtanRatio q11EdgeS003G010082P06AtanIndex q11EdgeS003G010082P06AtanSeries q11EdgeS003G010082P06AtanShifted
    q11EdgeS003G010082P06AtanIndex_exact q11EdgeS003G010082P06AtanRatio_exact q11EdgeS003G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P06AtanSeries.lo = N3.frac (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e0fed0bb8480e699
  have hBridge9 : q11EdgeS003G010082P06AtanSeries.hi = N3.frac (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317) (((4095 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b97ea6ed5093a52
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-1843878864405875424254599960650004503913871553980770744452125312383661217456705381526902470139499294382289164090880616510710804526944729162058436347 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P06AtanSeries.lo) = N3.frac (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 481 : Nat) : Int) + (-1843878864382616519351383936656375197572457325980231050358718175389828327852010909545795542493832228716408933254982582784295164672217275835992109317 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P06AtanSeries.hi) = N3.frac (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P06AtanShifted.lo = N3.frac (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ee8c92f10b1a1c0
  have hBridge21 : q11EdgeS003G010082P06AtanShifted.hi = N3.frac (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32adea5afb1d55f4
  have hInt22 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P06AtanSeries.lo) = q11EdgeS003G010082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P06AtanSeries.hi) = q11EdgeS003G010082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4599b70bb953312d : q11EdgeS003G010082P06AtanPositive.lo = N3.frac (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c78819cf6f23b6ce : q11EdgeS003G010082P06AtanPositive.hi = N3.frac (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P06AtanPositive_exact : atanP q11EdgeS003G010082P06AtanMagnitude = q11EdgeS003G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P06AtanMagnitude q11EdgeS003G010082P06AtanReduced q11EdgeS003G010082P06AtanShifted q11EdgeS003G010082P06AtanPositive
    q11EdgeS003G010082P06AtanReduced_exact q11EdgeS003G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06AtanMagnitude = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (435442920308793100209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359413692296293100208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P06AtanShifted.lo = N3.frac (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3ee8c92f10b1a1c0
  have hBridge24 : q11EdgeS003G010082P06AtanShifted.hi = N3.frac (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_32adea5afb1d55f4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (421478287395922532023963058398185412454031178183036508191208136389361532027011469452001861302432868049239109578373445544076853606703814549758617761702597284638731 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P06AtanShifted.hi) = N3.frac (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) - (421478287393704389995693265340953007831815450317383302493045182576697012044123489660382511181169857402089943013043127835678644512990426697176280871326816977506293 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) = (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P06AtanShifted.lo) = N3.frac (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P06AtanPositive.lo = N3.frac (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4599b70bb953312d
  have hBridge46 : q11EdgeS003G010082P06AtanPositive.hi = N3.frac (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c78819cf6f23b6ce
  have hInt47 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P06AtanShifted.hi) = q11EdgeS003G010082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) = (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P06AtanShifted.lo) = q11EdgeS003G010082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P06AtanValue_exact : atanI q11EdgeS003G010082P06AtanArgument = q11EdgeS003G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P06AtanArgument q11EdgeS003G010082P06AtanMagnitude q11EdgeS003G010082P06AtanPositive q11EdgeS003G010082P06AtanValue
    q11EdgeS003G010082P06AtanMagnitude_exact q11EdgeS003G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06AtanArgument = N3.frac (435442920308793100209) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (435442920308793100209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435442920308793100209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P06AtanPositive.lo = N3.frac (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4599b70bb953312d
  have hBridge10 : q11EdgeS003G010082P06AtanPositive.hi = N3.frac (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547) (((390529632568359375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c78819cf6f23b6ce
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1537047775366 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) ≤ (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 589872656348487481861668956404286262175843116770066192255436166016551828733664138013871845322334002251153209760125656574843945588348661333041066993493047576100864 rfl
  have hInt13 : (3408548259821620795170883291226190176838659865709228709557903798495890343877715530889087030031835183351238098938530523239524836176033960803956168254911012870246389 : Int) * 1099511627776 < ((1537047775366 : Int)+1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1848397972302938487740465873308203060875706679184267468398297611919601062514455257126328481987274385104554203520773414309261633865441150436302933006506952423899135 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P06AtanPositive.lo) = N3.frac (1537047775366) 1099511627776 := root129_rdn_cert (1537047775366 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1537047775368 : Int)-1) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) < (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 590474993242874424842499820102890025026310287842589589611124431201319415986797573959969645925115947098115990696260543425109663113733874522186025368225496245993471 rfl
  have hInt17 : (3408548259823838937211344437426679711308886267723444361871324501288326532163872179570387144609338790974088267140408882884701582336151844010959033042555742236225547 : Int) * 1099511627776 ≤ (1537047775368 : Int) * ((390529632568359375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1847795635408551544759635009609599298025239508111744071042609346734833475261321821180230681384492440257591422584638527458995916340055937247157974631774503754006528 rfl
  have hBridge18 : (rup q11EdgeS003G010082P06AtanPositive.hi) = N3.frac (1537047775368) 1099511627776 := root129_rup_cert (1537047775368 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P06AtanValue.lo = N3.frac (768523887683) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G010082P06AtanValue.hi = N3.frac (192130971921) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537047775366 : Int) * 549755813888 = (768523887683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P06AtanPositive.lo) = q11EdgeS003G010082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537047775368 : Int) * 137438953472 = (192130971921 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P06AtanPositive.hi) = q11EdgeS003G010082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P06 : EV := ⟨⟨((-636846957511 : Rat) / 1099511627776), ((-159211739377 : Rat) / 274877906944)⟩, ⟨((92235387145 : Rat) / 274877906944), ((368941548581 : Rat) / 1099511627776)⟩, ⟨((768523887683 : Rat) / 549755813888), ((192130971921 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G010082P06AtU_exact : edge q11EdgeS003G010082P06U q11EdgeS003G010082Y = q11EdgeS003G010082P06 := by
  refine q11Edge082_exact q11EdgeS003G010082P06U q11EdgeS003G010082Y q11EdgeS003G010082P06LogArgument q11EdgeS003G010082P06AtanArgument q11EdgeS003G010082P06LogValue q11EdgeS003G010082P06AtanValue q11EdgeS003G010082P06
    q11EdgeS003G010082P06LogArgument_exact q11EdgeS003G010082P06AtanArgument_exact q11EdgeS003G010082P06LogValue_exact q11EdgeS003G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P06U = N3.frac (435442920308793100209) (316027281943320205000) := rfl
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
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (435442920308793100209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 435442920308793100209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P06LogValue.lo = N3.frac (92235387145) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G010082P06LogValue.hi = N3.frac (368941548581) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (92235387145 : Int) * (274877906944 : Int) = (92235387145 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) = N3.frac (92235387145) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (368941548581 : Int) * (1099511627776 : Int) = (368941548581 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) = N3.frac (368941548581) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P06AtanValue.lo = N3.frac (768523887683) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G010082P06AtanValue.hi = N3.frac (192130971921) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((92235387145 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182642519799 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-182642519799) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (435442920308793100209 : Int) * (-182642519799 : Int) * (86868917797781222792385003520000 : Int) = (-79530392193833122998716873537991 : Int) * 316027281943320205000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (-79530392193833122998716873537991) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (768523887683 : Int) * (1085861472472265284904812544 : Int) = (365189236810648420750234375 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.lo) = N3.frac (365189236810648420750234375) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-79530392193833122998716873537991 : Int) * 1085861472472265284904812544 + (365189236810648420750234375 : Int) * 86868917797781222792385003520000) * (86868917797781222792385003520000 : Int) = (-50315253248981249338698123537991 : Int) * 86868917797781222792385003520000 * 1085861472472265284904812544 := rfl
  have hBridge57 : ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.lo)) = N3.frac (-50315253248981249338698123537991) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((368941548581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-730570079195 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-730570079195) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69495134238224978233908002816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (435442920308793100209 : Int) * (-730570079195 : Int) * (69495134238224978233908002816000 : Int) = (-63624313754979409814911740210351 : Int) * 316027281943320205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (-63624313754979409814911740210351) (69495134238224978233908002816000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (271465368118066321226203136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (192130971921 : Int) * (271465368118066321226203136 : Int) = (91297309202780900856328125 : Int) * 63205456388664041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.hi) = N3.frac (91297309202780900856328125) (271465368118066321226203136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69495134238224978233908002816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (271465368118066321226203136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69495134238224978233908002816000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-63624313754979409814911740210351 : Int) * 271465368118066321226203136 + (91297309202780900856328125 : Int) * 69495134238224978233908002816000) * (69495134238224978233908002816000 : Int) = (-40252202599067499195691740210351 : Int) * 69495134238224978233908002816000 * 271465368118066321226203136 := rfl
  have hBridge77 : ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.hi)) = N3.frac (-40252202599067499195691740210351) (69495134238224978233908002816000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86868917797781222792385003520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-636846957511 : Int) * 86868917797781222792385003520000 ≤ (-50315253248981249338698123537991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41084007641539751121800851881984 rfl
  have hInt80 : (-50315253248981249338698123537991 : Int) * 1099511627776 < ((-636846957511 : Int)+1) * 86868917797781222792385003520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45784910156241471670584151638015 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.lo))) = N3.frac (-636846957511) 1099511627776 := root129_rdn_cert (-636846957511 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69495134238224978233908002816000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-636846957508 : Int)-1) * 69495134238224978233908002816000 < (-40252202599067499195691740210351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23069856559463687375063691034623 rfl
  have hInt84 : (-40252202599067499195691740210351 : Int) * 1099511627776 ≤ (-636846957508 : Int) * 69495134238224978233908002816000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46425277678761290858844311781376 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.hi))) = N3.frac (-636846957508) 1099511627776 := root129_rup_cert (-636846957508 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P06.g.lo = N3.frac (-636846957511) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-636846957511 : Int) * 1099511627776 = (-636846957511 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.lo))) = q11EdgeS003G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P06.g.hi = N3.frac (-159211739377) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-636846957508 : Int) * 274877906944 = (-159211739377 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P06AtanValue.hi))) = q11EdgeS003G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P06.l.lo = N3.frac (92235387145) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92235387145 : Int) * 274877906944 = (92235387145 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.lo) = q11EdgeS003G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P06.l.hi = N3.frac (368941548581) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (368941548581 : Int) * 1099511627776 = (368941548581 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P06LogValue.hi) = q11EdgeS003G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P06.a.lo = N3.frac (768523887683) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (768523887683 : Int) * 549755813888 = (768523887683 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G010082P06AtanValue.lo = q11EdgeS003G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P06.a.hi = N3.frac (192130971921) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (192130971921 : Int) * 137438953472 = (192130971921 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G010082P06AtanValue.hi = q11EdgeS003G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P06_exact : edge (q11EdgeS003G010082X - pinnedEdge 6) q11EdgeS003G010082Y = q11EdgeS003G010082P06 := by
  rw [q11EdgeS003G010082P06U_exact]
  exact q11EdgeS003G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
