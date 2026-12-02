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
def q11EdgeS003G010082P02U : Rat := ((593456561280453202709 : Rat) / 316027281943320205000)
def q11EdgeS003G010082P02LogArgument : Rat := ((357971133638997022181048296407735444938681 : Rat) / 99873242932482800886878219161242025000000)
def q11EdgeS003G010082P02AtanArgument : Rat := ((593456561280453202709 : Rat) / 76029228012500000000)
theorem q11EdgeS003G010082P02U_exact : q11EdgeS003G010082X - pinnedEdge 2 = q11EdgeS003G010082P02U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (16 : Int) * 316027281943320205000) * (316027281943320205000 : Int) = (593456561280453202709 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 2) = N3.frac (593456561280453202709) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P02U = N3.frac (593456561280453202709) (316027281943320205000) := rfl
  have hInt9 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (593456561280453202709 : Int) * 316027281943320205000 = (593456561280453202709 : Int) * 316027281943320205000 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 2) = q11EdgeS003G010082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P02LogArgument_exact : q11EdgeS003G010082P02U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P02LogArgument := by
  have hBridge1 : q11EdgeS003G010082P02U = N3.frac (593456561280453202709) (316027281943320205000) := rfl
  have hInt2 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593456561280453202709 : Int) * (593456561280453202709 : Int) * (99873242932482800886878219161242025000000 : Int) = (352190690126820307480892046407735444938681 : Int) * 316027281943320205000 * 316027281943320205000 := rfl
  have hBridge6 : (q11EdgeS003G010082P02U * q11EdgeS003G010082P02U) = N3.frac (352190690126820307480892046407735444938681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02U ^ 2) = (q11EdgeS003G010082P02U * q11EdgeS003G010082P02U) := pow_two q11EdgeS003G010082P02U
  have hBridge8 : (q11EdgeS003G010082P02U ^ 2) = N3.frac (352190690126820307480892046407735444938681) (99873242932482800886878219161242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((352190690126820307480892046407735444938681 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 99873242932482800886878219161242025000000) * (99873242932482800886878219161242025000000 : Int) = (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P02U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P02LogArgument = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := rfl
  have hInt23 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 = (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P02U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P02AtanArgument_exact : q11EdgeS003G010082P02U / q11EdgeS003G010082Y = q11EdgeS003G010082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P02U = N3.frac (593456561280453202709) (316027281943320205000) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (593456561280453202709 : Int) * 63205456388664041 * (76029228012500000000 : Int) = (593456561280453202709 : Int) * 316027281943320205000 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P02U / q11EdgeS003G010082Y) = N3.frac (593456561280453202709) (76029228012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P02AtanArgument = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hInt10 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (593456561280453202709 : Int) * 76029228012500000000 = (593456561280453202709 : Int) * 76029228012500000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P02U / q11EdgeS003G010082Y) = q11EdgeS003G010082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P02LogK : Int := 2
def q11EdgeS003G010082P02LogDown : Rat := ((985232411323 : Rat) / 1099511627776)
def q11EdgeS003G010082P02LogUp : Rat := ((246308102831 : Rat) / 274877906944)
def q11EdgeS003G010082P02LogY : Rat := ((-114279216453 : Rat) / 2084744039099)
theorem q11EdgeS003G010082P02LogK_exact : logRed q11EdgeS003G010082P02LogArgument = q11EdgeS003G010082P02LogK := by
  have hBridge1 : q11EdgeS003G010082P02LogArgument = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := rfl
  have hInt2 : (99873242932482800886878219161242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (30467858824245083824947395568841822131721 : Int) * 357971133638997022181048296407735444938681 + (-109204564131767683642432762930721046269422 : Int) * 99873242932482800886878219161242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P02LogArgument.num = (357971133638997022181048296407735444938681 : Int) ∧ q11EdgeS003G010082P02LogArgument.den = (99873242932482800886878219161242025000000 : Nat) := N3.canonical hInt2 (30467858824245083824947395568841822131721) (-109204564131767683642432762930721046269422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 357971133638997022181048296407735444938681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (357971133638997022181048296407735444938681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 357971133638997022181048296407735444938681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99873242932482800886878219161242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99873242932482800886878219161242025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99873242932482800886878219161242025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357971133638997022181048296407735444938681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P02LogArgument / pow2z (2 : Int)) = N3.frac (357971133638997022181048296407735444938681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (399492971729931203547512876644968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399492971729931203547512876644968099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (357971133638997022181048296407735444938681 : Int) * 3 ≤ (4 : Int) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524058486002733747646906617356666065183957 rfl
  have hBridge42 : (q11EdgeS003G010082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (399492971729931203547512876644968100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399492971729931203547512876644968099999999 rfl
  have hInt45 : (2 : Int) * 399492971729931203547512876644968100000000 ≤ (357971133638997022181048296407735444938681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274927457457128659448119135933270134816043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 357971133638997022181048296407735444938681 : Int) - (Nat.log2 99873242932482800886878219161242025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G010082P02LogDown_exact : rdn (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK) = q11EdgeS003G010082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogArgument = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357971133638997022181048296407735444938681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK) = N3.frac (357971133638997022181048296407735444938681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (985232411323 : Int) * 399492971729931203547512876644968100000000 ≤ (357971133638997022181048296407735444938681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162455806285546905026761125086970516403456 rfl
  have hInt18 : (357971133638997022181048296407735444938681 : Int) * 1099511627776 < ((985232411323 : Int)+1) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237037165444384298520751751557997583596543 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK)) = N3.frac (985232411323) 1099511627776 := root129_rdn_cert (985232411323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P02LogDown = N3.frac (985232411323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (985232411323 : Int) * 1099511627776 = (985232411323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK)) = q11EdgeS003G010082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P02LogUp_exact : rup (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK) = q11EdgeS003G010082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogArgument = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := rfl
  have hInt10 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (399492971729931203547512876644968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (357971133638997022181048296407735444938681 : Int) * 1 * (399492971729931203547512876644968100000000 : Int) = (357971133638997022181048296407735444938681 : Int) * 99873242932482800886878219161242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK) = N3.frac (357971133638997022181048296407735444938681) (399492971729931203547512876644968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (399492971729931203547512876644968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((985232411324 : Int)-1) * 399492971729931203547512876644968100000000 < (357971133638997022181048296407735444938681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162455806285546905026761125086970516403455 rfl
  have hInt18 : (357971133638997022181048296407735444938681 : Int) * 1099511627776 ≤ (985232411324 : Int) * 399492971729931203547512876644968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237037165444384298520751751557997583596544 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK)) = N3.frac (985232411324) 1099511627776 := root129_rup_cert (985232411324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P02LogUp = N3.frac (246308102831) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (985232411324 : Int) * 274877906944 = (246308102831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P02LogArgument / pow2z q11EdgeS003G010082P02LogK)) = q11EdgeS003G010082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P02LogY_exact : logCoordinate q11EdgeS003G010082P02LogDown = q11EdgeS003G010082P02LogY := by
  have hBridge1 : q11EdgeS003G010082P02LogDown = N3.frac (985232411323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((985232411323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-114279216453 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P02LogDown - (1 : Rat)) = N3.frac (-114279216453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((985232411323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2084744039099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P02LogDown + (1 : Rat)) = N3.frac (2084744039099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114279216453 : Int) * 1099511627776 * (2084744039099 : Int) = (-114279216453 : Int) * 1099511627776 * (2084744039099 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P02LogDown - (1 : Rat)) / (q11EdgeS003G010082P02LogDown + (1 : Rat))) = N3.frac (-114279216453) (2084744039099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P02LogDown = ((q11EdgeS003G010082P02LogDown - (1 : Rat)) / (q11EdgeS003G010082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P02LogDown = N3.frac (-114279216453) (2084744039099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt23 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114279216453 : Int) * 2084744039099 = (-114279216453 : Int) * 2084744039099 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P02LogDown = q11EdgeS003G010082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P02LogH0 : Rat := ((597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252 : Rat) / 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385)
def q11EdgeS003G010082P02LogH1 : Rat := ((137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089 : Rat) / 412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155)
def q11EdgeS003G010082P02LogH2 : Rat := ((6334910722867801963076602284291288578357118013867124820046703336105874880352 : Rat) / 31606555874622113239808175089893804847385692115912439790748827554240947429385)
def q11EdgeS003G010082P02LogH3 : Rat := ((208266759654623977275336266082950903153750242243655 : Rat) / 1454459685730219686553732492542744011690461378177277)
def q11EdgeS003G010082P02LogH4 : Rat := ((47925272447964945881160692 : Rat) / 430269613147322471232448299)
def q11EdgeS003G010082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P02LogP1 : Rat := ((13059739313111625901209 : Rat) / 4346157708558812840731801)
def q11EdgeS003G010082P02LogP2 : Rat := ((170556790926433322309748923400654721427661681 : Rat) / 18889086827665190734464058344710961190785212703601)
def q11EdgeS003G010082P02LogP3 : Rat := ((2227427227580101505736306091717829804389012333279368731243180872329 : Rat) / 82094950323693800622878376856867025577625174327045298157789162478547915401)
def q11EdgeS003G010082P02LogP4 : Rat := ((29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761 : Rat) / 356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201)
def q11EdgeS003G010082P02LogP5 : Rat := ((379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049 : Rat) / 1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001)
def q11EdgeS003G010082P02LogP6 : Rat := ((4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241 : Rat) / 6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801)
theorem q11EdgeS003G010082P02LogH6_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 6 0 = q11EdgeS003G010082P02LogH6 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P02LogH5_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 5 1 = q11EdgeS003G010082P02LogH5 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4346157708558812840731801 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH6)) = q11EdgeS003G010082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 5 0 q11EdgeS003G010082P02LogH6 q11EdgeS003G010082P02LogH5 q11EdgeS003G010082P02LogH6_exact hBridge32
theorem q11EdgeS003G010082P02LogH4_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 4 2 = q11EdgeS003G010082P02LogH4 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH4 = N3.frac (47925272447964945881160692) (430269613147322471232448299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47807734794146941248049811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (1 : Int) * (47807734794146941248049811 : Int) = (13059739313111625901209 : Int) * 4346157708558812840731801 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH5) = N3.frac (13059739313111625901209) (47807734794146941248049811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47807734794146941248049811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (430269613147322471232448299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47807734794146941248049811 + (13059739313111625901209 : Int) * 9) * (430269613147322471232448299 : Int) = (47925272447964945881160692 : Int) * 9 * 47807734794146941248049811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH5)) = N3.frac (47925272447964945881160692) (430269613147322471232448299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430269613147322471232448299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (430269613147322471232448299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47925272447964945881160692 : Int) * 430269613147322471232448299 = (47925272447964945881160692 : Int) * 430269613147322471232448299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH5)) = q11EdgeS003G010082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 4 1 q11EdgeS003G010082P02LogH5 q11EdgeS003G010082P02LogH4 q11EdgeS003G010082P02LogH5_exact hBridge32
theorem q11EdgeS003G010082P02LogH3_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 3 3 = q11EdgeS003G010082P02LogH3 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH3 = N3.frac (208266759654623977275336266082950903153750242243655) (1454459685730219686553732492542744011690461378177277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH4 = N3.frac (47925272447964945881160692) (430269613147322471232448299) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430269613147322471232448299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207779955104317098079104641791820573098637339739611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (47925272447964945881160692 : Int) * (207779955104317098079104641791820573098637339739611 : Int) = (69543507186697028033089184447190007873271786292 : Int) * 4346157708558812840731801 * 430269613147322471232448299 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH4) = N3.frac (69543507186697028033089184447190007873271786292) (207779955104317098079104641791820573098637339739611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207779955104317098079104641791820573098637339739611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1454459685730219686553732492542744011690461378177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207779955104317098079104641791820573098637339739611 + (69543507186697028033089184447190007873271786292 : Int) * 7) * (1454459685730219686553732492542744011690461378177277 : Int) = (208266759654623977275336266082950903153750242243655 : Int) * 7 * 207779955104317098079104641791820573098637339739611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH4)) = N3.frac (208266759654623977275336266082950903153750242243655) (1454459685730219686553732492542744011690461378177277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1454459685730219686553732492542744011690461378177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1454459685730219686553732492542744011690461378177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208266759654623977275336266082950903153750242243655 : Int) * 1454459685730219686553732492542744011690461378177277 = (208266759654623977275336266082950903153750242243655 : Int) * 1454459685730219686553732492542744011690461378177277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH4)) = q11EdgeS003G010082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 3 2 q11EdgeS003G010082P02LogH4 q11EdgeS003G010082P02LogH3 q11EdgeS003G010082P02LogH4_exact hBridge32
theorem q11EdgeS003G010082P02LogH2_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 2 4 = q11EdgeS003G010082P02LogH2 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH2 = N3.frac (6334910722867801963076602284291288578357118013867124820046703336105874880352) (31606555874622113239808175089893804847385692115912439790748827554240947429385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH3 = N3.frac (208266759654623977275336266082950903153750242243655) (1454459685730219686553732492542744011690461378177277) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1454459685730219686553732492542744011690461378177277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6321311174924422647961635017978760969477138423182487958149765510848189485877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (208266759654623977275336266082950903153750242243655 : Int) * (6321311174924422647961635017978760969477138423182487958149765510848189485877 : Int) = (2719909588675863022993453262505521775995918136927372379387565051537078895 : Int) * 4346157708558812840731801 * 1454459685730219686553732492542744011690461378177277 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH3) = N3.frac (2719909588675863022993453262505521775995918136927372379387565051537078895) (6321311174924422647961635017978760969477138423182487958149765510848189485877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6321311174924422647961635017978760969477138423182487958149765510848189485877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31606555874622113239808175089893804847385692115912439790748827554240947429385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6321311174924422647961635017978760969477138423182487958149765510848189485877 + (2719909588675863022993453262505521775995918136927372379387565051537078895 : Int) * 5) * (31606555874622113239808175089893804847385692115912439790748827554240947429385 : Int) = (6334910722867801963076602284291288578357118013867124820046703336105874880352 : Int) * 5 * 6321311174924422647961635017978760969477138423182487958149765510848189485877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH3)) = N3.frac (6334910722867801963076602284291288578357118013867124820046703336105874880352) (31606555874622113239808175089893804847385692115912439790748827554240947429385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31606555874622113239808175089893804847385692115912439790748827554240947429385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31606555874622113239808175089893804847385692115912439790748827554240947429385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6334910722867801963076602284291288578357118013867124820046703336105874880352 : Int) * 31606555874622113239808175089893804847385692115912439790748827554240947429385 = (6334910722867801963076602284291288578357118013867124820046703336105874880352 : Int) * 31606555874622113239808175089893804847385692115912439790748827554240947429385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH3)) = q11EdgeS003G010082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 2 3 q11EdgeS003G010082P02LogH3 q11EdgeS003G010082P02LogH2 q11EdgeS003G010082P02LogH3_exact hBridge32
theorem q11EdgeS003G010082P02LogH1_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 1 5 = q11EdgeS003G010082P02LogH1 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH1 = N3.frac (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089) (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH2 = N3.frac (6334910722867801963076602284291288578357118013867124820046703336105874880352) (31606555874622113239808175089893804847385692115912439790748827554240947429385) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31606555874622113239808175089893804847385692115912439790748827554240947429385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (6334910722867801963076602284291288578357118013867124820046703336105874880352 : Int) * (137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385 : Int) = (82732282612489021517608753321721908862484018190507970881579868021805551714554470790334687047145568 : Int) * 4346157708558812840731801 * 31606555874622113239808175089893804847385692115912439790748827554240947429385 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH2) = N3.frac (82732282612489021517608753321721908862484018190507970881579868021805551714554470790334687047145568) (137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385 + (82732282612489021517608753321721908862484018190507970881579868021805551714554470790334687047145568 : Int) * 3) * (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 : Int) = (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089 : Int) * 3 * 137367076455483728318487128830298697307118764162620421117429260513741279163009824079906410873171372385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH2)) = N3.frac (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089) (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089 : Int) * 412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 = (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089 : Int) * 412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH2)) = q11EdgeS003G010082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 1 4 q11EdgeS003G010082P02LogH2 q11EdgeS003G010082P02LogH1 q11EdgeS003G010082P02LogH2_exact hBridge32
theorem q11EdgeS003G010082P02LogH0_exact : hsum (q11EdgeS003G010082P02LogY ^ 2) 0 6 = q11EdgeS003G010082P02LogH0 := by
  have hBridge1 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt2 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge6 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge8 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P02LogH0 = N3.frac (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252) (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P02LogH1 = N3.frac (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089) (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155) := rfl
  have hInt19 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13059739313111625901209 : Int) * (137615273303321195383039955090263863033706216217191945030074000117806695818153487492277414934312809089 : Int) * (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) = (599073198281328205904215687263165480181848702225627662701593949460334778527360514753368351447756693789652172902890663762867 : Int) * 4346157708558812840731801 * 412101229366451184955461386490896091921356292487861263352287781541223837489029472239719232619514117155 := rfl
  have hBridge23 : ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH1) = N3.frac (599073198281328205904215687263165480181848702225627662701593949460334778527360514753368351447756693789652172902890663762867) (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 + (599073198281328205904215687263165480181848702225627662701593949460334778527360514753368351447756693789652172902890663762867 : Int) * 1) * (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) = (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252 : Int) * 1 * 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH1)) = N3.frac (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252) (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252 : Int) * 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 = (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252 : Int) * 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P02LogY ^ 2) * q11EdgeS003G010082P02LogH1)) = q11EdgeS003G010082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 0 5 q11EdgeS003G010082P02LogH1 q11EdgeS003G010082P02LogH0 q11EdgeS003G010082P02LogH1_exact hBridge32
theorem q11EdgeS003G010082P02LogP0_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P02LogP0 := by
  have hBridge1 : q11EdgeS003G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P02LogP1_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P02LogP1 := by
  have hBridge1 : q11EdgeS003G010082P02LogP1 = N3.frac (13059739313111625901209) (4346157708558812840731801) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13059739313111625901209 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 1 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP0 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13059739313111625901209 : Int) * 4346157708558812840731801 = (13059739313111625901209 : Int) * 4346157708558812840731801 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP0 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 0 q11EdgeS003G010082P02LogP0 q11EdgeS003G010082P02LogP1 q11EdgeS003G010082P02LogP0_exact hBridge19
theorem q11EdgeS003G010082P02LogP2_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P02LogP2 := by
  have hBridge1 : q11EdgeS003G010082P02LogP2 = N3.frac (170556790926433322309748923400654721427661681) (18889086827665190734464058344710961190785212703601) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP1 = N3.frac (13059739313111625901209) (4346157708558812840731801) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18889086827665190734464058344710961190785212703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13059739313111625901209 : Int) * (13059739313111625901209 : Int) * (18889086827665190734464058344710961190785212703601 : Int) = (170556790926433322309748923400654721427661681 : Int) * 4346157708558812840731801 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP1 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (170556790926433322309748923400654721427661681) (18889086827665190734464058344710961190785212703601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18889086827665190734464058344710961190785212703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18889086827665190734464058344710961190785212703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170556790926433322309748923400654721427661681 : Int) * 18889086827665190734464058344710961190785212703601 = (170556790926433322309748923400654721427661681 : Int) * 18889086827665190734464058344710961190785212703601 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP1 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 1 q11EdgeS003G010082P02LogP1 q11EdgeS003G010082P02LogP2 q11EdgeS003G010082P02LogP1_exact hBridge19
theorem q11EdgeS003G010082P02LogP3_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P02LogP3 := by
  have hBridge1 : q11EdgeS003G010082P02LogP3 = N3.frac (2227427227580101505736306091717829804389012333279368731243180872329) (82094950323693800622878376856867025577625174327045298157789162478547915401) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP2 = N3.frac (170556790926433322309748923400654721427661681) (18889086827665190734464058344710961190785212703601) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (18889086827665190734464058344710961190785212703601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82094950323693800622878376856867025577625174327045298157789162478547915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170556790926433322309748923400654721427661681 : Int) * (13059739313111625901209 : Int) * (82094950323693800622878376856867025577625174327045298157789162478547915401 : Int) = (2227427227580101505736306091717829804389012333279368731243180872329 : Int) * 18889086827665190734464058344710961190785212703601 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP2 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (2227427227580101505736306091717829804389012333279368731243180872329) (82094950323693800622878376856867025577625174327045298157789162478547915401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82094950323693800622878376856867025577625174327045298157789162478547915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82094950323693800622878376856867025577625174327045298157789162478547915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2227427227580101505736306091717829804389012333279368731243180872329 : Int) * 82094950323693800622878376856867025577625174327045298157789162478547915401 = (2227427227580101505736306091717829804389012333279368731243180872329 : Int) * 82094950323693800622878376856867025577625174327045298157789162478547915401 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP2 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 2 q11EdgeS003G010082P02LogP2 q11EdgeS003G010082P02LogP3 q11EdgeS003G010082P02LogP2_exact hBridge19
theorem q11EdgeS003G010082P02LogP4_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P02LogP4 := by
  have hBridge1 : q11EdgeS003G010082P02LogP4 = N3.frac (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761) (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP3 = N3.frac (2227427227580101505736306091717829804389012333279368731243180872329) (82094950323693800622878376856867025577625174327045298157789162478547915401) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (82094950323693800622878376856867025577625174327045298157789162478547915401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2227427227580101505736306091717829804389012333279368731243180872329 : Int) * (13059739313111625901209 : Int) * (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 : Int) = (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761 : Int) * 82094950323693800622878376856867025577625174327045298157789162478547915401 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP3 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761) (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761 : Int) * 356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 = (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761 : Int) * 356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP3 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 3 q11EdgeS003G010082P02LogP3 q11EdgeS003G010082P02LogP4 q11EdgeS003G010082P02LogP3_exact hBridge19
theorem q11EdgeS003G010082P02LogP5_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P02LogP5 := by
  have hBridge1 : q11EdgeS003G010082P02LogP5 = N3.frac (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049) (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP4 = N3.frac (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761) (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29089618931123088062651024848222238650020963677019033716559225998516310149786515395745761 : Int) * (13059739313111625901209 : Int) * (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 : Int) = (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049 : Int) * 356797601183074619009057477481295317680827958863949145759556520814912413410415127480276391878367201 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP4 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049) (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049 : Int) * 1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 = (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049 : Int) * 1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP4 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 4 q11EdgeS003G010082P02LogP4 q11EdgeS003G010082P02LogP5 q11EdgeS003G010082P02LogP4_exact hBridge19
theorem q11EdgeS003G010082P02LogP6_exact : (q11EdgeS003G010082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P02LogP6 := by
  have hBridge1 : q11EdgeS003G010082P02LogP6 = N3.frac (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241) (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801) := rfl
  have hBridge2 : q11EdgeS003G010082P02LogP5 = N3.frac (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049) (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001) := rfl
  have hBridge3 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hInt4 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge8 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge10 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge9.trans hBridge8
  have hInt11 : (1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379902839958224387342777598213568318760897087437734570894610926906932415603575759688455941444808066856266525049 : Int) * (13059739313111625901209 : Int) * (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 : Int) = (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241 : Int) * 1550698644777112755628784606694112654742845071668674583181226264483462612241647815356207740544964704316232362006641836059001 * 4346157708558812840731801 := rfl
  have hBridge15 : (q11EdgeS003G010082P02LogP5 * (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241) (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241 : Int) * 6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 = (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241 : Int) * 6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 := rfl
  have hBridge19 : (q11EdgeS003G010082P02LogP5 * (q11EdgeS003G010082P02LogY ^ 2)) = q11EdgeS003G010082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02LogY ^ 2) 5 q11EdgeS003G010082P02LogP5 q11EdgeS003G010082P02LogP6 q11EdgeS003G010082P02LogP5_exact hBridge19
def q11EdgeS003G010082P02LogPositive : QI := ⟨((1403582161723 : Rat) / 1099511627776), ((1403582161725 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P02LogPositive_exact : logPos q11EdgeS003G010082P02LogArgument q11EdgeS003G010082P02LogK = q11EdgeS003G010082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P02LogArgument q11EdgeS003G010082P02LogK q11EdgeS003G010082P02LogDown q11EdgeS003G010082P02LogUp q11EdgeS003G010082P02LogY q11EdgeS003G010082P02LogH0 q11EdgeS003G010082P02LogP6 q11EdgeS003G010082P02LogPositive
    q11EdgeS003G010082P02LogDown_exact q11EdgeS003G010082P02LogUp_exact q11EdgeS003G010082P02LogY_exact q11EdgeS003G010082P02LogH0_exact q11EdgeS003G010082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02LogDown = N3.frac (985232411323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P02LogUp = N3.frac (246308102831) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G010082P02LogY = N3.frac (-114279216453) (2084744039099) := rfl
  have hBridge7 : q11EdgeS003G010082P02LogH0 = N3.frac (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252) (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385) := rfl
  have hBridge8 : q11EdgeS003G010082P02LogP6 = N3.frac (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241) (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (985232411323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985232411322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2084744039099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2084744039098 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114279216453 : Int) * 1 < (0 : Int) * 2084744039099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114279216452 rfl
  have hBridge16 : q11EdgeS003G010082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G010082P02LogY) = N3.frac (114279216453) (2084744039099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114279216453) (2084744039099))
  have hInt18 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114279216453 : Int) * (597618051437469739122986289264496537556177201294665342187473705775593440491561769426893348461259167855539111545459997546478252 : Int) * (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) = (-68295322656442692111873192538608669983451418033976812474039620127575079030462162168355622728150190928293813963310934409066837088165080156 : Int) * 2084744039099 * 597018978239188410917082073577233372075995352592439714524772111826133105713034408912139980109811411161749459372557106882715385 := rfl
  have hBridge22 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0) = N3.frac (-68295322656442692111873192538608669983451418033976812474039620127575079030462162168355622728150190928293813963310934409066837088165080156) (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68295322656442692111873192538608669983451418033976812474039620127575079030462162168355622728150190928293813963310934409066837088165080156 : Int) * (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) = (-136590645312885384223746385077217339966902836067953624948079240255150158060924324336711245456300381856587627926621868818133674176330160312 : Int) * 1 * 1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) = N3.frac (-136590645312885384223746385077217339966902836067953624948079240255150158060924324336711245456300381856587627926621868818133674176330160312) (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14050301041943232759012423260725381105607344732044398043221759537671778280224888749365075372651860308115056232422048674126349802061770335407252104323529231328299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114279216453 : Int) * (4961432054165177305938007499154036184730849211991156734746076296115280606369478129938573168613316637999783491585188425664693397884241 : Int) * (14050301041943232759012423260725381105607344732044398043221759537671778280224888749365075372651860308115056232422048674126349802061770335407252104323529231328299 : Int) = (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 2084744039099 * 6739580868649752859668014969975049116127879173922769520869418039432372682909052248287579442298810642301337204511472542879262320949475258642652990801 := rfl
  have hBridge32 : ((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) = N3.frac (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173) (14050301041943232759012423260725381105607344732044398043221759537671778280224888749365075372651860308115056232422048674126349802061770335407252104323529231328299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2084744039099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114279216453 : Int) * (-114279216453 : Int) * (4346157708558812840731801 : Int) = (13059739313111625901209 : Int) * 2084744039099 * 2084744039099 := rfl
  have hBridge37 : (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) = N3.frac (13059739313111625901209) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G010082P02LogY ^ 2) = (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogY) := pow_two q11EdgeS003G010082P02LogY
  have hBridge39 : (q11EdgeS003G010082P02LogY ^ 2) = N3.frac (13059739313111625901209) (4346157708558812840731801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4346157708558812840731801 - (13059739313111625901209 : Int) * 1) * (4346157708558812840731801 : Int) = (4333097969245701214830592 : Int) * 1 * 4346157708558812840731801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2)) = N3.frac (4333097969245701214830592) (4346157708558812840731801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14050301041943232759012423260725381105607344732044398043221759537671778280224888749365075372651860308115056232422048674126349802061770335407252104323529231328299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4346157708558812840731801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14008081389279186727976555670518332028528737061644414320530699181670864149581523406030291986646430407995737181320528225182684900778846356821284349181349077188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4333097969245701214830592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 4346157708558812840731801 * (14008081389279186727976555670518332028528737061644414320530699181670864149581523406030291986646430407995737181320528225182684900778846356821284349181349077188608 : Int) = (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 14050301041943232759012423260725381105607344732044398043221759537671778280224888749365075372651860308115056232422048674126349802061770335407252104323529231328299 * (4333097969245701214830592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))) = N3.frac (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173) (14008081389279186727976555670518332028528737061644414320530699181670864149581523406030291986646430407995737181320528225182684900778846356821284349181349077188608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14008081389279186727976555670518332028528737061644414320530699181670864149581523406030291986646430407995737181320528225182684900778846356821284349181349077188608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * (7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 : Int) = (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 1 * 14008081389279186727976555670518332028528737061644414320530699181670864149581523406030291986646430407995737181320528225182684900778846356821284349181349077188608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2)))) = N3.frac (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173) (7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G010082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G010082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G010082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G010082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((246308102831 : Int) * 1099511627776 - (985232411323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (985232411323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (985232411323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (985232411323 : Int) = (1 : Int) * 1099511627776 * (985232411323 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) / q11EdgeS003G010082P02LogDown) = N3.frac (1) (985232411323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-136590645312885384223746385077217339966902836067953624948079240255150158060924324336711245456300381856587627926621868818133674176330160312 : Int) * 7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 - (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115) * (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) = (-295930323911611975989383813779732958497451534130188809092858517282851033197581860919093771791289764527570628224741754724757292313121524223515759168363068138543957 : Int) * 1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 * 7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) = N3.frac (-295930323911611975989383813779732958497451534130188809092858517282851033197581860919093771791289764527570628224741754724757292313121524223515759168363068138543957) (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G010082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-295930323911611975989383813779732958497451534130188809092858517282851033197581860919093771791289764527570628224741754724757292313121524223515759168363068138543957 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) * (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Int) = (328282317381013428374711587700791186930379195358672933121425968427955386506676035064760790006888958388068427989633709223276137980190745813084839909341242952980783563038012634811 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogK : Rat) * L2.lo)) = N3.frac (328282317381013428374711587700791186930379195358672933121425968427955386506676035064760790006888958388068427989633709223276137980190745813084839909341242952980783563038012634811) (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-136590645312885384223746385077217339966902836067953624948079240255150158060924324336711245456300381856587627926621868818133674176330160312 : Int) * 7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 + (566988567634794717560412961195361315543451010643641883611895559036210675456130681703899862729939277932203502601999852185325797216693229476617173 : Int) * 1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115) * (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) = (-295930323911611539408186734987800436979471413701975840635580321678600652038001403036873670570664852524676326171497746928060288773235341522651902314576371143320747 : Int) * 1244631756113123634702949028844687803831446470144315431229031909700924835626592506047062704749809762864506579943424305238709924593728838115 * 7004040694639593363988277835259166014264368530822207160265349590835432074790761703015145993323215203997868590660264112591342450389423178410642174590674538594304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) = N3.frac (-295930323911611539408186734987800436979471413701975840635580321678600652038001403036873670570664852524676326171497746928060288773235341522651902314576371143320747) (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (985232411323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-295930323911611539408186734987800436979471413701975840635580321678600652038001403036873670570664852524676326171497746928060288773235341522651902314576371143320747 : Int) * 985232411323 + (1 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) * (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) = (-295930323908874565231895450975024082801606251574213344079730350387752995519393583614168830644192754449150316933110766555562974509554429855779228294021617460356267 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 * 985232411323 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) / q11EdgeS003G010082P02LogDown)) = N3.frac (-295930323908874565231895450975024082801606251574213344079730350387752995519393583614168830644192754449150316933110766555562974509554429855779228294021617460356267) (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G010082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-295930323908874565231895450975024082801606251574213344079730350387752995519393583614168830644192754449150316933110766555562974509554429855779228294021617460356267 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040) * (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Int) = (328282317381274488208512997816946941266365929414108592801230935417837964134963598053983147169811426248265683477694647474416034050516167884010730313197645018788496544685010028869 : Int) * 2696555667436243445135486966574778915491781884366549756702159592471641348794443255660831207429437853539179407404201683347666843399927923688097237217409697358807040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) / q11EdgeS003G010082P02LogDown)) + ((q11EdgeS003G010082P02LogK : Rat) * L2.hi)) = N3.frac (328282317381274488208512997816946941266365929414108592801230935417837964134963598053983147169811426248265683477694647474416034050516167884010730313197645018788496544685010028869) (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1403582161723 : Int) * 257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 ≤ (328282317381013428374711587700791186930379195358672933121425968427955386506676035064760790006888958388068427989633709223276137980190745813084839909341242952980783563038012634811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79640639050887647894282894540953358975526936401424556745263588970975949325142672927453803154183698961068514596745161507811546981743436726133890215010480051870379865097252110336 rfl
  have hInt115 : (328282317381013428374711587700791186930379195358672933121425968427955386506676035064760790006888958388068427989633709223276137980190745813084839909341242952980783563038012634811 : Int) * 1099511627776 < ((1403582161723 : Int)+1) * 257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177522949228478220210221401435187513549858146259875125557417341402372415389903566511636087080709895164600908259032739507247623111786066494242814689298763852129620134902747889663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogK : Rat) * L2.lo))) = N3.frac (1403582161723) 1099511627776 := root129_rdn_cert (1403582161723 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1403582161725 : Int)-1) * 257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 < (328282317381274488208512997816946941266365929414108592801230935417837964134963598053983147169811426248265683477694647474416034050516167884010730313197645018788496544685010028869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109515373581442242528345284074756462884217849118855083698322509778767430306102702104899783167818086961030642133617076271722968126176614912087848445668808814366898028638942265343 rfl
  have hInt119 : (328282317381274488208512997816946941266365929414108592801230935417837964134963598053983147169811426248265683477694647474416034050516167884010730313197645018788496544685010028869 : Int) * 1099511627776 ≤ (1403582161725 : Int) * 257163588279365868104504295976140872525385082661299682302680930373348364715046239439089890234893594125669422855777901015059170093529503220376704904309243904000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147648214697923625576159011901384409641167233542444598604358420594580934408943537334190107067075507164638780722160824743336201967352888308288856458640435089633101971361057734656 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) / q11EdgeS003G010082P02LogDown)) + ((q11EdgeS003G010082P02LogK : Rat) * L2.hi))) = N3.frac (1403582161725) 1099511627776 := root129_rup_cert (1403582161725 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G010082P02LogPositive.lo = N3.frac (1403582161723) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G010082P02LogPositive.hi = N3.frac (1403582161725) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1403582161723 : Int) * 1099511627776 = (1403582161723 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogK : Rat) * L2.lo))) = q11EdgeS003G010082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1403582161725 : Int) * 1099511627776 = (1403582161725 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G010082P02LogY * q11EdgeS003G010082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G010082P02LogY) * q11EdgeS003G010082P02LogP6) / ((1 : Rat) - (q11EdgeS003G010082P02LogY ^ 2))))) + ((q11EdgeS003G010082P02LogUp - q11EdgeS003G010082P02LogDown) / q11EdgeS003G010082P02LogDown)) + ((q11EdgeS003G010082P02LogK : Rat) * L2.hi))) = q11EdgeS003G010082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G010082P02LogValue : QI := ⟨((1403582161723 : Rat) / 1099511627776), ((1403582161725 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G010082P02LogValue_exact : logI q11EdgeS003G010082P02LogArgument = q11EdgeS003G010082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P02LogArgument q11EdgeS003G010082P02LogK q11EdgeS003G010082P02LogPositive q11EdgeS003G010082P02LogValue q11EdgeS003G010082P02LogK_exact q11EdgeS003G010082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02LogArgument = N3.frac (357971133638997022181048296407735444938681) (99873242932482800886878219161242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt7 : (0 : Int) * 99873242932482800886878219161242025000000 < (357971133638997022181048296407735444938681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357971133638997022181048296407735444938680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P02LogPositive.lo = N3.frac (1403582161723) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G010082P02LogPositive.hi = N3.frac (1403582161725) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G010082P02LogValue.lo = N3.frac (1403582161723) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G010082P02LogValue.hi = N3.frac (1403582161725) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1403582161723 : Int) * 1099511627776 = (1403582161723 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G010082P02LogPositive.lo = q11EdgeS003G010082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1403582161725 : Int) * 1099511627776 = (1403582161725 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G010082P02LogPositive.hi = q11EdgeS003G010082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P02AtanMagnitude : Rat := ((593456561280453202709 : Rat) / 76029228012500000000)
def q11EdgeS003G010082P02AtanReduced : Rat := ((76029228012500000000 : Rat) / 593456561280453202709)
def q11EdgeS003G010082P02AtanRatio : Rat := ((-289339649230453202709 : Rat) / 2449855473134312810836)
def q11EdgeS003G010082P02AtanDown : Rat := ((-32464395573 : Rat) / 274877906944)
def q11EdgeS003G010082P02AtanUp : Rat := ((-129857582291 : Rat) / 1099511627776)
def q11EdgeS003G010082P02AtanIndex : Nat := 1
theorem q11EdgeS003G010082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P02AtanArgument = q11EdgeS003G010082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P02AtanArgument = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (0 : Int) * 76029228012500000000 ≤ (593456561280453202709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593456561280453202709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P02AtanMagnitude = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (593456561280453202709 : Int) * 76029228012500000000 = (593456561280453202709 : Int) * 76029228012500000000 := rfl
  have hBridge11 : q11EdgeS003G010082P02AtanArgument = q11EdgeS003G010082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P02AtanMagnitude = q11EdgeS003G010082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P02AtanMagnitude = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt5 : (1 : Int) * 76029228012500000000 < (593456561280453202709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517427333267953202708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (76029228012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 76029228012500000000 * (593456561280453202709 : Int) = (76029228012500000000 : Int) * 1 * (593456561280453202709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P02AtanMagnitude) = N3.frac (76029228012500000000) (593456561280453202709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P02AtanReduced = N3.frac (76029228012500000000) (593456561280453202709) := rfl
  have hInt14 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (76029228012500000000 : Int) * 593456561280453202709 = (76029228012500000000 : Int) * 593456561280453202709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P02AtanMagnitude) = q11EdgeS003G010082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P02AtanIndex_exact : atIdx q11EdgeS003G010082P02AtanReduced = q11EdgeS003G010082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P02AtanReduced = N3.frac (76029228012500000000) (593456561280453202709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (593456561280453202709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593456561280453202708 rfl
  have hInt12 : (1 : Int) * 593456561280453202709 ≤ (76029228012500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14777262819546797291 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (593456561280453202709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593456561280453202708 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (76029228012500000000 : Int) * 8 < (3 : Int) * 593456561280453202709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1172135859741359608126 rfl
  have hBridge25 : q11EdgeS003G010082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P02AtanIndex]
theorem q11EdgeS003G010082P02AtanRatio_exact : (q11EdgeS003G010082P02AtanReduced - (q11EdgeS003G010082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P02AtanReduced * ((q11EdgeS003G010082P02AtanIndex : Rat) / 4)) = q11EdgeS003G010082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P02AtanReduced = N3.frac (76029228012500000000) (593456561280453202709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2373826245121812810836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((76029228012500000000 : Int) * 4 - (1 : Int) * 593456561280453202709) * (2373826245121812810836 : Int) = (-289339649230453202709 : Int) * 593456561280453202709 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P02AtanReduced - ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-289339649230453202709) (2373826245121812810836) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76029228012500000000 : Int) * (1 : Int) * (593456561280453202709 : Int) = (19007307003125000000 : Int) * 593456561280453202709 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P02AtanReduced * ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (19007307003125000000) (593456561280453202709) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 593456561280453202709 + (19007307003125000000 : Int) * 1) * (593456561280453202709 : Int) = (612463868283578202709 : Int) * 1 * 593456561280453202709 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P02AtanReduced * ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (612463868283578202709) (593456561280453202709) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2373826245121812810836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (593456561280453202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2449855473134312810836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612463868283578202709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-289339649230453202709 : Int) * 593456561280453202709 * (2449855473134312810836 : Int) = (-289339649230453202709 : Int) * 2373826245121812810836 * (612463868283578202709 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P02AtanReduced - ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P02AtanReduced * ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-289339649230453202709) (2449855473134312810836) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P02AtanRatio = N3.frac (-289339649230453202709) (2449855473134312810836) := rfl
  have hInt35 : (2449855473134312810836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2449855473134312810836 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-289339649230453202709 : Int) * 2449855473134312810836 = (-289339649230453202709 : Int) * 2449855473134312810836 := rfl
  have hBridge38 : ((q11EdgeS003G010082P02AtanReduced - ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P02AtanReduced * ((q11EdgeS003G010082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P02AtanDown_exact : rdn q11EdgeS003G010082P02AtanRatio = q11EdgeS003G010082P02AtanDown := by
  have hBridge1 : q11EdgeS003G010082P02AtanRatio = N3.frac (-289339649230453202709) (2449855473134312810836) := rfl
  have hInt2 : 0 < (2449855473134312810836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129857582292 : Int) * 2449855473134312810836 ≤ (-289339649230453202709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 533154341240616470928 rfl
  have hInt4 : (-289339649230453202709 : Int) * 1099511627776 < ((-129857582292 : Int)+1) * 2449855473134312810836 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916701131893696339907 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P02AtanRatio) = N3.frac (-129857582292) 1099511627776 := root129_rdn_cert (-129857582292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129857582292 : Int) * 274877906944 = (-32464395573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P02AtanRatio) = q11EdgeS003G010082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P02AtanUp_exact : rup q11EdgeS003G010082P02AtanRatio = q11EdgeS003G010082P02AtanUp := by
  have hBridge1 : q11EdgeS003G010082P02AtanRatio = N3.frac (-289339649230453202709) (2449855473134312810836) := rfl
  have hInt2 : 0 < (2449855473134312810836 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129857582291 : Int)-1) * 2449855473134312810836 < (-289339649230453202709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533154341240616470927 rfl
  have hInt4 : (-289339649230453202709 : Int) * 1099511627776 ≤ (-129857582291 : Int) * 2449855473134312810836 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1916701131893696339908 rfl
  have hBridge5 : (rup q11EdgeS003G010082P02AtanRatio) = N3.frac (-129857582291) 1099511627776 := root129_rup_cert (-129857582291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P02AtanUp = N3.frac (-129857582291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129857582291 : Int) * 1099511627776 = (-129857582291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P02AtanRatio) = q11EdgeS003G010082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P02AtanH0 : Rat := ((943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G010082P02AtanH1 : Rat := ((12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G010082P02AtanH2 : Rat := ((32887273183111695038572290517086212471338936506199681198002782072236517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G010082P02AtanH3 : Rat := ((62125367466027119914713130791446188027457505111 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G010082P02AtanH4 : Rat := ((821651068165775559625535 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G010082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P02AtanP1 : Rat := ((1053936979920221998329 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G010082P02AtanP2 : Rat := ((1110783157643358427703227142390618078792241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G010082P02AtanP3 : Rat := ((1170695446512889037744497045637838010637965242947569787840165289 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G010082P02AtanP4 : Rat := ((1233839223304150060227403875122247099283034957423625093607593383889785398093241802081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G010082P02AtanP5 : Rat := ((1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G010082P02AtanP6 : Rat := ((1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G010082P02AtanH6_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 6 0 = q11EdgeS003G010082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P02AtanH5_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 5 1 = q11EdgeS003G010082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1053936979920221998329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH6)) = q11EdgeS003G010082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 5 0 q11EdgeS003G010082P02AtanH6 q11EdgeS003G010082P02AtanH5 q11EdgeS003G010082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1360e403c32eb10d : q11EdgeS003G010082P02AtanH4 = N3.frac (821651068165775559625535) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanH4_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 4 2 = q11EdgeS003G010082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH4 = N3.frac (821651068165775559625535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1360e403c32eb10d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1053936979920221998329 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1053936979920221998329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH5) = N3.frac (-1053936979920221998329) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1053936979920221998329 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821651068165775559625535 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH5)) = N3.frac (821651068165775559625535) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821651068165775559625535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821651068165775559625535 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH5)) = q11EdgeS003G010082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 4 1 q11EdgeS003G010082P02AtanH5 q11EdgeS003G010082P02AtanH4 q11EdgeS003G010082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7bcaa60f855b1a0b : q11EdgeS003G010082P02AtanH3 = N3.frac (62125367466027119914713130791446188027457505111) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanH3_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 3 3 = q11EdgeS003G010082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH3 = N3.frac (62125367466027119914713130791446188027457505111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7bcaa60f855b1a0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH4 = N3.frac (821651068165775559625535) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_1360e403c32eb10d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1053936979920221998329 : Int) * (821651068165775559625535 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-96218716147873550264493123475942567626192335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH4) = N3.frac (-96218716147873550264493123475942567626192335) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-96218716147873550264493123475942567626192335 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62125367466027119914713130791446188027457505111 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH4)) = N3.frac (62125367466027119914713130791446188027457505111) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62125367466027119914713130791446188027457505111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62125367466027119914713130791446188027457505111 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH4)) = q11EdgeS003G010082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 3 2 q11EdgeS003G010082P02AtanH4 q11EdgeS003G010082P02AtanH3 q11EdgeS003G010082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8aaac08401e5a842 : q11EdgeS003G010082P02AtanH2 = N3.frac (32887273183111695038572290517086212471338936506199681198002782072236517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanH2_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 2 4 = q11EdgeS003G010082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH2 = N3.frac (32887273183111695038572290517086212471338936506199681198002782072236517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8aaac08401e5a842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH3 = N3.frac (62125367466027119914713130791446188027457505111) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7bcaa60f855b1a0b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1053936979920221998329 : Int) * (62125367466027119914713130791446188027457505111 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-65476222163578637691494414024394503716405084474060819743373150959519 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH3) = N3.frac (-65476222163578637691494414024394503716405084474060819743373150959519) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-65476222163578637691494414024394503716405084474060819743373150959519 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32887273183111695038572290517086212471338936506199681198002782072236517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH3)) = N3.frac (32887273183111695038572290517086212471338936506199681198002782072236517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32887273183111695038572290517086212471338936506199681198002782072236517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32887273183111695038572290517086212471338936506199681198002782072236517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH3)) = q11EdgeS003G010082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 2 3 q11EdgeS003G010082P02AtanH3 q11EdgeS003G010082P02AtanH2 q11EdgeS003G010082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce3fbd01dccd9966 : q11EdgeS003G010082P02AtanH1 = N3.frac (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanH1_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 1 5 = q11EdgeS003G010082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH1 = N3.frac (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce3fbd01dccd9966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH2 = N3.frac (32887273183111695038572290517086212471338936506199681198002782072236517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8aaac08401e5a842
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1053936979920221998329 : Int) * (32887273183111695038572290517086212471338936506199681198002782072236517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-34661113376420045936676945083493618569354893985166304562586873100337163342677126304066780093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH2) = N3.frac (-34661113376420045936676945083493618569354893985166304562586873100337163342677126304066780093) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-34661113376420045936676945083493618569354893985166304562586873100337163342677126304066780093 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH2)) = N3.frac (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH2)) = q11EdgeS003G010082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 1 4 q11EdgeS003G010082P02AtanH2 q11EdgeS003G010082P02AtanH1 q11EdgeS003G010082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9ddb1ebe349cd93f : q11EdgeS003G010082P02AtanH0 = N3.frac (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanH0_exact : hsum (-q11EdgeS003G010082P02AtanDown ^ 2) 0 6 = q11EdgeS003G010082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge8 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (-1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P02AtanH0 = N3.frac (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ddb1ebe349cd93f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P02AtanH1 = N3.frac (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce3fbd01dccd9966
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1053936979920221998329 : Int) * (12444158274091174153603594605351288616368980623026668390230864548721977316514122731177527495881 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4371786196348298084172798149291896460782326771577519176188330237785234280183894023791769131244267902338652378794283 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH1) = N3.frac (-4371786196348298084172798149291896460782326771577519176188330237785234280183894023791769131244267902338652378794283) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4371786196348298084172798149291896460782326771577519176188330237785234280183894023791769131244267902338652378794283 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH1)) = N3.frac (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P02AtanDown ^ 2)) * q11EdgeS003G010082P02AtanH1)) = q11EdgeS003G010082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P02AtanDown ^ 2) 0 5 q11EdgeS003G010082P02AtanH1 q11EdgeS003G010082P02AtanH0 q11EdgeS003G010082P02AtanH1_exact hBridge33
theorem q11EdgeS003G010082P02AtanP0_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e10efdd0e653961 : q11EdgeS003G010082P02AtanP1 = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP1_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP1 = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4e10efdd0e653961
  have hBridge2 : q11EdgeS003G010082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP0 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1053936979920221998329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1053936979920221998329 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP0 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 0 q11EdgeS003G010082P02AtanP0 q11EdgeS003G010082P02AtanP1 q11EdgeS003G010082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6aa84cb8ad0bb2c3 : q11EdgeS003G010082P02AtanP2 = N3.frac (1110783157643358427703227142390618078792241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP2_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP2 = N3.frac (1110783157643358427703227142390618078792241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6aa84cb8ad0bb2c3
  have hBridge2 : q11EdgeS003G010082P02AtanP1 = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4e10efdd0e653961
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1053936979920221998329 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1110783157643358427703227142390618078792241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP1 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1110783157643358427703227142390618078792241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1110783157643358427703227142390618078792241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1110783157643358427703227142390618078792241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP1 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 1 q11EdgeS003G010082P02AtanP1 q11EdgeS003G010082P02AtanP2 q11EdgeS003G010082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cc61f7a36f63501 : q11EdgeS003G010082P02AtanP3 = N3.frac (1170695446512889037744497045637838010637965242947569787840165289) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP3_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP3 = N3.frac (1170695446512889037744497045637838010637965242947569787840165289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1cc61f7a36f63501
  have hBridge2 : q11EdgeS003G010082P02AtanP2 = N3.frac (1110783157643358427703227142390618078792241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6aa84cb8ad0bb2c3
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1110783157643358427703227142390618078792241 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1170695446512889037744497045637838010637965242947569787840165289 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP2 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1170695446512889037744497045637838010637965242947569787840165289) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1170695446512889037744497045637838010637965242947569787840165289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1170695446512889037744497045637838010637965242947569787840165289 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP2 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 2 q11EdgeS003G010082P02AtanP2 q11EdgeS003G010082P02AtanP3 q11EdgeS003G010082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66e7bb76ef658518 : q11EdgeS003G010082P02AtanP4 = N3.frac (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP4_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP4 = N3.frac (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66e7bb76ef658518
  have hBridge2 : q11EdgeS003G010082P02AtanP3 = N3.frac (1170695446512889037744497045637838010637965242947569787840165289) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1cc61f7a36f63501
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1170695446512889037744497045637838010637965242947569787840165289 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP3 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP3 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 3 q11EdgeS003G010082P02AtanP3 q11EdgeS003G010082P02AtanP4 q11EdgeS003G010082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5eb776e8d1adac40 : q11EdgeS003G010082P02AtanP5 = N3.frac (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP5_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP5 = N3.frac (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5eb776e8d1adac40
  have hBridge2 : q11EdgeS003G010082P02AtanP4 = N3.frac (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66e7bb76ef658518
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1233839223304150060227403875122247099283034957423625093607593383889785398093241802081 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP4 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP4 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 4 q11EdgeS003G010082P02AtanP4 q11EdgeS003G010082P02AtanP5 q11EdgeS003G010082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2049fa9676790443 : q11EdgeS003G010082P02AtanP6 = N3.frac (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanP6_exact : (q11EdgeS003G010082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P02AtanP6 = N3.frac (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2049fa9676790443
  have hBridge2 : q11EdgeS003G010082P02AtanP5 = N3.frac (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5eb776e8d1adac40
  have hBridge3 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32464395573 : Int) * (-32464395573 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1053936979920221998329 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P02AtanDown ^ 2) = (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanDown) := pow_two q11EdgeS003G010082P02AtanDown
  have hBridge10 : (q11EdgeS003G010082P02AtanDown ^ 2) = N3.frac (1053936979920221998329) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1300388784716288308324384327740581661642627523845607146073710899512076958916241179326092810679774930722649 : Int) * (1053936979920221998329 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P02AtanP5 * (q11EdgeS003G010082P02AtanDown ^ 2)) = N3.frac (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P02AtanP5 * (q11EdgeS003G010082P02AtanDown ^ 2)) = q11EdgeS003G010082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P02AtanDown ^ 2) 5 q11EdgeS003G010082P02AtanP5 q11EdgeS003G010082P02AtanP6 q11EdgeS003G010082P02AtanP5_exact hBridge19
def q11EdgeS003G010082P02AtanSeries : QI := ⟨((-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733 : Rat) / (5005 * 2 ^ 494)), ((-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS003G010082P02AtanShifted : QI := ⟨((3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299 : Rat) / (477313995361328125 * 2 ^ 494)), ((3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G010082P02AtanPositive : QI := ⟨((35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Rat) / (477313995361328125 * 2 ^ 494)), ((35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS003G010082P02AtanValue : QI := ⟨((793505369999 : Rat) / 549755813888), ((49594085625 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_adb99a8224cff67d : q11EdgeS003G010082P02AtanSeries.lo = N3.frac (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56b6a32e5b144f4a : q11EdgeS003G010082P02AtanSeries.hi = N3.frac (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanSeries_exact : atser q11EdgeS003G010082P02AtanRatio = q11EdgeS003G010082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P02AtanRatio q11EdgeS003G010082P02AtanDown q11EdgeS003G010082P02AtanUp q11EdgeS003G010082P02AtanH0 q11EdgeS003G010082P02AtanP6 q11EdgeS003G010082P02AtanSeries
    q11EdgeS003G010082P02AtanDown_exact q11EdgeS003G010082P02AtanUp_exact q11EdgeS003G010082P02AtanH0_exact q11EdgeS003G010082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02AtanDown = N3.frac (-32464395573) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G010082P02AtanUp = N3.frac (-129857582291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P02AtanH0 = N3.frac (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9ddb1ebe349cd93f
  have hBridge7 : q11EdgeS003G010082P02AtanP6 = N3.frac (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2049fa9676790443
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-32464395573 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32464395572 rfl
  have hBridge11 : q11EdgeS003G010082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-32464395573 : Int) * (943738987904393857961291604260413810723948899423997291271317479801877445846467736313364012626924014704570833637963477 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-30637915820990904509646945962713846056014626575538639912712550733157587070026614416458905992263028083582456274421220987454487321 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) = N3.frac (-30637915820990904509646945962713846056014626575538639912712550733157587070026614416458905992263028083582456274421220987454487321) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P02AtanDown) = N3.frac (32464395573) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32464395573) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32464395573 : Int) * (1370527828486012637844664770815818363806478356289679686597160283579363814377321912777480204934237694661225733590924598840453521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) = N3.frac (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat)) = N3.frac (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-30637915820990904509646945962713846056014626575538639912712550733157587070026614416458905992263028083582456274421220987454487321 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) - (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat))) = N3.frac (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-30637915820990904509646945962713846056014626575538639912712550733157587070026614416458905992263028083582456274421220987454487321 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (44493357567774611972466387247342113288331139378650993923152877744605323209627523256769120499162198970689622440342889939572820220464662533 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30094161089812917934925942936562462492707571428242600705621015434385861506020782096669047470509164245131338483976736850508999478636850740750915954995323 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) + (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat))) = N3.frac (-30094161089812917934925942936562462492707571428242600705621015434385861506020782096669047470509164245131338483976736850508999478636850740750915954995323) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-129857582291 : Int) * 274877906944 - (-32464395573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G010082P02AtanUp - q11EdgeS003G010082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-30094161089812917934925942936562462492707571428242600705621015434385861506020782096669047470509164245131338483976736850508999478636850740750915954995323 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) + (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P02AtanUp - q11EdgeS003G010082P02AtanDown)) = N3.frac (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P02AtanSeries.lo = N3.frac (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_adb99a8224cff67d
  have hBridge53 : q11EdgeS003G010082P02AtanSeries.hi = N3.frac (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56b6a32e5b144f4a
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) - (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat))) = q11EdgeS003G010082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P02AtanDown * q11EdgeS003G010082P02AtanH0) + (((-q11EdgeS003G010082P02AtanDown) * q11EdgeS003G010082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P02AtanUp - q11EdgeS003G010082P02AtanDown)) = q11EdgeS003G010082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3d566d325c3c7ba7 : q11EdgeS003G010082P02AtanShifted.lo = N3.frac (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cd6906c9bb79627 : q11EdgeS003G010082P02AtanShifted.hi = N3.frac (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanShifted_exact : atanS q11EdgeS003G010082P02AtanReduced = q11EdgeS003G010082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P02AtanReduced q11EdgeS003G010082P02AtanRatio q11EdgeS003G010082P02AtanIndex q11EdgeS003G010082P02AtanSeries q11EdgeS003G010082P02AtanShifted
    q11EdgeS003G010082P02AtanIndex_exact q11EdgeS003G010082P02AtanRatio_exact q11EdgeS003G010082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P02AtanSeries.lo = N3.frac (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_adb99a8224cff67d
  have hBridge9 : q11EdgeS003G010082P02AtanSeries.hi = N3.frac (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56b6a32e5b144f4a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-30094161089847177820253129387781261610888024855474615682942576699706689221884128195540460663416876467915693377184167859788063503890321812320673745145733 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P02AtanSeries.lo) = N3.frac (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-30094161089580096954759574137381703090564885815798442304965653713316494565419239719900563847709318727766705738656313399588080296521180937157238108385403 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P02AtanSeries.hi) = N3.frac (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P02AtanShifted.lo = N3.frac (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d566d325c3c7ba7
  have hBridge21 : q11EdgeS003G010082P02AtanShifted.hi = N3.frac (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cd6906c9bb79627
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P02AtanSeries.lo) = q11EdgeS003G010082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P02AtanSeries.hi) = q11EdgeS003G010082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ae6ccea3f1858de9 : q11EdgeS003G010082P02AtanPositive.lo = N3.frac (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f23b4527c446ef11 : q11EdgeS003G010082P02AtanPositive.hi = N3.frac (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G010082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P02AtanPositive_exact : atanP q11EdgeS003G010082P02AtanMagnitude = q11EdgeS003G010082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P02AtanMagnitude q11EdgeS003G010082P02AtanReduced q11EdgeS003G010082P02AtanShifted q11EdgeS003G010082P02AtanPositive
    q11EdgeS003G010082P02AtanReduced_exact q11EdgeS003G010082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02AtanMagnitude = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (1 : Int) * 76029228012500000000 < (593456561280453202709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517427333267953202708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P02AtanShifted.lo = N3.frac (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3d566d325c3c7ba7
  have hBridge24 : q11EdgeS003G010082P02AtanShifted.hi = N3.frac (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6cd6906c9bb79627
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3110673307797455772116886005111903532665242144498321858399650172292827242887823704431331223607988470032215697783221301509306441577849613747527526591130361085171017333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P02AtanShifted.hi) = N3.frac (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (3110673307771984955885584315948141014766693113174353442388001311704360812348214795188588423629591446855192849519890564654813865187729387124018975633263703135985916299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P02AtanShifted.lo) = N3.frac (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P02AtanPositive.lo = N3.frac (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae6ccea3f1858de9
  have hBridge46 : q11EdgeS003G010082P02AtanPositive.hi = N3.frac (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f23b4527c446ef11
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P02AtanShifted.hi) = q11EdgeS003G010082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P02AtanShifted.lo) = q11EdgeS003G010082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P02AtanValue_exact : atanI q11EdgeS003G010082P02AtanArgument = q11EdgeS003G010082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P02AtanArgument q11EdgeS003G010082P02AtanMagnitude q11EdgeS003G010082P02AtanPositive q11EdgeS003G010082P02AtanValue
    q11EdgeS003G010082P02AtanMagnitude_exact q11EdgeS003G010082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02AtanArgument = N3.frac (593456561280453202709) (76029228012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (76029228012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76029228012499999999 rfl
  have hInt7 : (0 : Int) * 76029228012500000000 ≤ (593456561280453202709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593456561280453202709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P02AtanPositive.lo = N3.frac (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae6ccea3f1858de9
  have hBridge10 : q11EdgeS003G010082P02AtanPositive.hi = N3.frac (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f23b4527c446ef11
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1587010739998 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8420467363043007776805167037997081544092617797550936755863226805667272728576241526774496451167864365496792937389286943271327271188606873422996490857516167019733450752 rfl
  have hInt13 : (35237254716965573594570002245704955700928421782970545175134569236193819095059594012761580129271296268612206770425139857938239721722379987660688784245434709834496530827 : Int) * 1099511627776 < ((1587010739998 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15992581846850025220171230048119789331331966115008720447340024105153017197662706799322584870445850190214041109896088287340730726115827295261350901142483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P02AtanPositive.lo) = N3.frac (1587010739998) 1099511627776 := root129_rdn_cert (1587010739998 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1587010740000 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12012876902624014134341073205946181160273079114040111900150251899997662697912138660864908955902102429995295371617777338315111022086148243625247338086837324190995972095 rfl
  have hInt17 : (35237254716991044410923369180918183383811852799725097945523341016345083811615219176558424378880888033419715025296539167571286468348927090437257625189823538627103368821 : Int) * 1099511627776 ≤ (1587010740000 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12400172307269018862635323880170689715151504798519545303052999010822627228326809665232172365711612125715538675667597892296946975218285925059100053913162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS003G010082P02AtanPositive.hi) = N3.frac (1587010740000) 1099511627776 := root129_rup_cert (1587010740000 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P02AtanValue.lo = N3.frac (793505369999) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G010082P02AtanValue.hi = N3.frac (49594085625) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1587010739998 : Int) * 549755813888 = (793505369999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P02AtanPositive.lo) = q11EdgeS003G010082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1587010740000 : Int) * 34359738368 = (49594085625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P02AtanPositive.hi) = q11EdgeS003G010082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P02 : EV := ⟨⟨((-91266382133 : Rat) / 274877906944), ((-22816595533 : Rat) / 68719476736)⟩, ⟨((1403582161723 : Rat) / 2199023255552), ((1403582161725 : Rat) / 2199023255552)⟩, ⟨((793505369999 : Rat) / 549755813888), ((49594085625 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G010082P02AtU_exact : edge q11EdgeS003G010082P02U q11EdgeS003G010082Y = q11EdgeS003G010082P02 := by
  refine q11Edge082_exact q11EdgeS003G010082P02U q11EdgeS003G010082Y q11EdgeS003G010082P02LogArgument q11EdgeS003G010082P02AtanArgument q11EdgeS003G010082P02LogValue q11EdgeS003G010082P02AtanValue q11EdgeS003G010082P02
    q11EdgeS003G010082P02LogArgument_exact q11EdgeS003G010082P02AtanArgument_exact q11EdgeS003G010082P02LogValue_exact q11EdgeS003G010082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P02U = N3.frac (593456561280453202709) (316027281943320205000) := rfl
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
  have hInt18 : (0 : Int) * 316027281943320205000 ≤ (593456561280453202709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 593456561280453202709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P02LogValue.lo = N3.frac (1403582161723) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G010082P02LogValue.hi = N3.frac (1403582161725) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1403582161723 : Int) * (2199023255552 : Int) = (1403582161723 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) = N3.frac (1403582161723) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1403582161725 : Int) * (2199023255552 : Int) = (1403582161725 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) = N3.frac (1403582161725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P02AtanValue.lo = N3.frac (793505369999) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G010082P02AtanValue.hi = N3.frac (49594085625) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1403582161723 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-795441093829 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) - (1 : Rat)) = N3.frac (-795441093829) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (593456561280453202709 : Int) * (-795441093829 : Int) * (694951342382249782339080028160000 : Int) = (-472059736244920664399693225982761 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) - (1 : Rat))) = N3.frac (-472059736244920664399693225982761) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (793505369999 : Int) * (1085861472472265284904812544 : Int) = (377060004404982174356171875 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.lo) = N3.frac (377060004404982174356171875) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-472059736244920664399693225982761 : Int) * 1085861472472265284904812544 + (377060004404982174356171875 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (-230741333425732072811743225982761 : Int) * 694951342382249782339080028160000 * 1085861472472265284904812544 := rfl
  have hBridge57 : ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.lo)) = N3.frac (-230741333425732072811743225982761) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1403582161725 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-795441093827 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) - (1 : Rat)) = N3.frac (-795441093827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (593456561280453202709 : Int) * (-795441093827 : Int) * (694951342382249782339080028160000 : Int) = (-472059736243733751277132319577343 : Int) * 316027281943320205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) - (1 : Rat))) = N3.frac (-472059736243733751277132319577343) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67866342029516580306550784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (49594085625 : Int) * (67866342029516580306550784 : Int) = (23566250275341084814453125 : Int) * 63205456388664041 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.hi) = N3.frac (23566250275341084814453125) (67866342029516580306550784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67866342029516580306550784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (694951342382249782339080028160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-472059736243733751277132319577343 : Int) * 67866342029516580306550784 + (23566250275341084814453125 : Int) * 694951342382249782339080028160000) * (694951342382249782339080028160000 : Int) = (-230741333424241042777132319577343 : Int) * 694951342382249782339080028160000 * 67866342029516580306550784 := rfl
  have hBridge77 : ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.hi)) = N3.frac (-230741333424241042777132319577343) (694951342382249782339080028160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-365065528532 : Int) * 694951342382249782339080028160000 ≤ (-230741333425732072811743225982761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 667478983167862110428879036350464 rfl
  have hInt80 : (-230741333425732072811743225982761 : Int) * 1099511627776 < ((-365065528532 : Int)+1) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27472359214387671910200991809535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.lo))) = N3.frac (-365065528532) 1099511627776 := root129_rdn_cert (-365065528532 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (694951342382249782339080028160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-365065528528 : Int)-1) * 694951342382249782339080028160000 < (-230741333424241042777132319577343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222029816439056084035569117560831 rfl
  have hInt84 : (-230741333424241042777132319577343 : Int) * 1099511627776 ≤ (-365065528528 : Int) * 694951342382249782339080028160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 472921525943193698303510910599168 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.hi))) = N3.frac (-365065528528) 1099511627776 := root129_rup_cert (-365065528528 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P02.g.lo = N3.frac (-91266382133) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-365065528532 : Int) * 274877906944 = (-91266382133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.lo))) = q11EdgeS003G010082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P02.g.hi = N3.frac (-22816595533) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-365065528528 : Int) * 68719476736 = (-22816595533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P02AtanValue.hi))) = q11EdgeS003G010082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P02.l.lo = N3.frac (1403582161723) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1403582161723 : Int) * 2199023255552 = (1403582161723 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.lo) = q11EdgeS003G010082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P02.l.hi = N3.frac (1403582161725) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1403582161725 : Int) * 2199023255552 = (1403582161725 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P02LogValue.hi) = q11EdgeS003G010082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P02.a.lo = N3.frac (793505369999) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (793505369999 : Int) * 549755813888 = (793505369999 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G010082P02AtanValue.lo = q11EdgeS003G010082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P02.a.hi = N3.frac (49594085625) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (49594085625 : Int) * 34359738368 = (49594085625 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G010082P02AtanValue.hi = q11EdgeS003G010082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P02_exact : edge (q11EdgeS003G010082X - pinnedEdge 2) q11EdgeS003G010082Y = q11EdgeS003G010082P02 := by
  rw [q11EdgeS003G010082P02U_exact]
  exact q11EdgeS003G010082P02AtU_exact

end Li2Lean.P0.Q11Data
end
