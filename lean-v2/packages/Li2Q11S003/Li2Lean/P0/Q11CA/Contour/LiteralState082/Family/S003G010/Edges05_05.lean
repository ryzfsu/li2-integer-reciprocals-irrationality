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
def q11EdgeS003G010082P05U : Rat := ((237473165275854062917 : Rat) / 158013640971660102500)
def q11EdgeS003G010082P05LogArgument : Rat := ((57838615104177278549152771137816194548889 : Rat) / 24968310733120700221719554790310506250000)
def q11EdgeS003G010082P05AtanArgument : Rat := ((237473165275854062917 : Rat) / 38014614006250000000)
theorem q11EdgeS003G010082P05U_exact : q11EdgeS003G010082X - pinnedEdge 5 = q11EdgeS003G010082P05U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (28 : Int) * 316027281943320205000) * (158013640971660102500 : Int) = (237473165275854062917 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 5) = N3.frac (237473165275854062917) (158013640971660102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P05U = N3.frac (237473165275854062917) (158013640971660102500) := rfl
  have hInt9 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (237473165275854062917 : Int) * 158013640971660102500 = (237473165275854062917 : Int) * 158013640971660102500 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 5) = q11EdgeS003G010082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P05LogArgument_exact : q11EdgeS003G010082P05U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P05LogArgument := by
  have hBridge1 : q11EdgeS003G010082P05U = N3.frac (237473165275854062917) (158013640971660102500) := rfl
  have hInt2 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (237473165275854062917 : Int) * (237473165275854062917 : Int) * (24968310733120700221719554790310506250000 : Int) = (56393504226133099874113708637816194548889 : Int) * 158013640971660102500 * 158013640971660102500 := rfl
  have hBridge6 : (q11EdgeS003G010082P05U * q11EdgeS003G010082P05U) = N3.frac (56393504226133099874113708637816194548889) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05U ^ 2) = (q11EdgeS003G010082P05U * q11EdgeS003G010082P05U) := pow_two q11EdgeS003G010082P05U
  have hBridge8 : (q11EdgeS003G010082P05U ^ 2) = N3.frac (56393504226133099874113708637816194548889) (24968310733120700221719554790310506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt10 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15205845602500000 : Int) * (15205845602500000 : Int) * (3994929717299312035475128766449681 : Int) = (231217740487068588006250000000000 : Int) * 63205456388664041 * 63205456388664041 := rfl
  have hBridge14 : (q11EdgeS003G010082Y * q11EdgeS003G010082Y) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G010082Y ^ 2) = (q11EdgeS003G010082Y * q11EdgeS003G010082Y) := pow_two q11EdgeS003G010082Y
  have hBridge16 : (q11EdgeS003G010082Y ^ 2) = N3.frac (231217740487068588006250000000000) (3994929717299312035475128766449681) := hBridge15.trans hBridge14
  have hInt17 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3994929717299312035475128766449681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((56393504226133099874113708637816194548889 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 24968310733120700221719554790310506250000) * (24968310733120700221719554790310506250000 : Int) = (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P05U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P05LogArgument = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := rfl
  have hInt23 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 = (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P05U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P05AtanArgument_exact : q11EdgeS003G010082P05U / q11EdgeS003G010082Y = q11EdgeS003G010082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P05U = N3.frac (237473165275854062917) (158013640971660102500) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (237473165275854062917 : Int) * 63205456388664041 * (38014614006250000000 : Int) = (237473165275854062917 : Int) * 158013640971660102500 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P05U / q11EdgeS003G010082Y) = N3.frac (237473165275854062917) (38014614006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P05AtanArgument = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hInt10 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237473165275854062917 : Int) * 38014614006250000000 = (237473165275854062917 : Int) * 38014614006250000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P05U / q11EdgeS003G010082Y) = q11EdgeS003G010082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P05LogK : Int := 1
def q11EdgeS003G010082P05LogDown : Rat := ((636749423311 : Rat) / 549755813888)
def q11EdgeS003G010082P05LogUp : Rat := ((1273498846623 : Rat) / 1099511627776)
def q11EdgeS003G010082P05LogY : Rat := ((86993609423 : Rat) / 1186505237199)
theorem q11EdgeS003G010082P05LogK_exact : logRed q11EdgeS003G010082P05LogArgument = q11EdgeS003G010082P05LogK := by
  have hBridge1 : q11EdgeS003G010082P05LogArgument = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := rfl
  have hInt2 : (24968310733120700221719554790310506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12165120713747229321999303116926591540009 : Int) * 57838615104177278549152771137816194548889 + (-28180269870036906530456373472537683981688 : Int) * 24968310733120700221719554790310506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P05LogArgument.num = (57838615104177278549152771137816194548889 : Int) ∧ q11EdgeS003G010082P05LogArgument.den = (24968310733120700221719554790310506250000 : Nat) := N3.canonical hInt2 (12165120713747229321999303116926591540009) (-28180269870036906530456373472537683981688) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57838615104177278549152771137816194548889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57838615104177278549152771137816194548889 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57838615104177278549152771137816194548889 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24968310733120700221719554790310506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24968310733120700221719554790310506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24968310733120700221719554790310506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49936621466241400443439109580621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57838615104177278549152771137816194548889 : Int) * 1 * (49936621466241400443439109580621012500000 : Int) = (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P05LogArgument / pow2z (1 : Int)) = N3.frac (57838615104177278549152771137816194548889) (49936621466241400443439109580621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49936621466241400443439109580621012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49936621466241400443439109580621012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57838615104177278549152771137816194548889 : Int) * 3 ≤ (4 : Int) * 49936621466241400443439109580621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26230640552433766126298124909035466353333 rfl
  have hBridge42 : (q11EdgeS003G010082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49936621466241400443439109580621012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49936621466241400443439109580621012499999 rfl
  have hInt45 : (2 : Int) * 49936621466241400443439109580621012500000 ≤ (57838615104177278549152771137816194548889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73642602380049034760580094252206558646667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57838615104177278549152771137816194548889 : Int) - (Nat.log2 24968310733120700221719554790310506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G010082P05LogDown_exact : rdn (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK) = q11EdgeS003G010082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogArgument = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := rfl
  have hInt10 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49936621466241400443439109580621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57838615104177278549152771137816194548889 : Int) * 1 * (49936621466241400443439109580621012500000 : Int) = (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK) = N3.frac (57838615104177278549152771137816194548889) (49936621466241400443439109580621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49936621466241400443439109580621012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273498846622 : Int) * 49936621466241400443439109580621012500000 ≤ (57838615104177278549152771137816194548889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45669380706985621433946157094997627340864 rfl
  have hInt18 : (57838615104177278549152771137816194548889 : Int) * 1099511627776 < ((1273498846622 : Int)+1) * 49936621466241400443439109580621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4267240759255779009492952485623385159135 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK)) = N3.frac (1273498846622) 1099511627776 := root129_rdn_cert (1273498846622 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P05LogDown = N3.frac (636749423311) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273498846622 : Int) * 549755813888 = (636749423311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK)) = q11EdgeS003G010082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P05LogUp_exact : rup (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK) = q11EdgeS003G010082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G010082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogArgument = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := rfl
  have hInt10 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49936621466241400443439109580621012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57838615104177278549152771137816194548889 : Int) * 1 * (49936621466241400443439109580621012500000 : Int) = (57838615104177278549152771137816194548889 : Int) * 24968310733120700221719554790310506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK) = N3.frac (57838615104177278549152771137816194548889) (49936621466241400443439109580621012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49936621466241400443439109580621012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273498846623 : Int)-1) * 49936621466241400443439109580621012500000 < (57838615104177278549152771137816194548889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45669380706985621433946157094997627340863 rfl
  have hInt18 : (57838615104177278549152771137816194548889 : Int) * 1099511627776 ≤ (1273498846623 : Int) * 49936621466241400443439109580621012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4267240759255779009492952485623385159136 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK)) = N3.frac (1273498846623) 1099511627776 := root129_rup_cert (1273498846623 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P05LogUp = N3.frac (1273498846623) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273498846623 : Int) * 1099511627776 = (1273498846623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P05LogArgument / pow2z q11EdgeS003G010082P05LogK)) = q11EdgeS003G010082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P05LogY_exact : logCoordinate q11EdgeS003G010082P05LogDown = q11EdgeS003G010082P05LogY := by
  have hBridge1 : q11EdgeS003G010082P05LogDown = N3.frac (636749423311) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((636749423311 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (86993609423 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P05LogDown - (1 : Rat)) = N3.frac (86993609423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((636749423311 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1186505237199 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P05LogDown + (1 : Rat)) = N3.frac (1186505237199) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86993609423 : Int) * 549755813888 * (1186505237199 : Int) = (86993609423 : Int) * 549755813888 * (1186505237199 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P05LogDown - (1 : Rat)) / (q11EdgeS003G010082P05LogDown + (1 : Rat))) = N3.frac (86993609423) (1186505237199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P05LogDown = ((q11EdgeS003G010082P05LogDown - (1 : Rat)) / (q11EdgeS003G010082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P05LogDown = N3.frac (86993609423) (1186505237199) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt23 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86993609423 : Int) * 1186505237199 = (86993609423 : Int) * 1186505237199 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P05LogDown = q11EdgeS003G010082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P05LogH0 : Rat := ((101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132 : Rat) / 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685)
def q11EdgeS003G010082P05LogH1 : Rat := ((24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543 : Rat) / 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685)
def q11EdgeS003G010082P05LogH2 : Rat := ((10269771233100123551922247147526050840907060654205444292309513647244748512 : Rat) / 51151619915955914883331329085115342623757076933302698048544248386046574685)
def q11EdgeS003G010082P05LogH3 : Rat := ((7297432161456486011478422951229509371883711358845 : Rat) / 50868403614885514935496160757888095906902765674159)
def q11EdgeS003G010082P05LogH4 : Rat := ((576068609245599298391036 : Rat) / 5161913818969069262340537)
def q11EdgeS003G010082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P05LogP1 : Rat := ((7567888080441474392929 : Rat) / 1407794677900655253365601)
def q11EdgeS003G010082P05LogP2 : Rat := ((57272929998088143991940130412252029085199041 : Rat) / 1981885855125409672811538730826808931437770091201)
def q11EdgeS003G010082P05LogP3 : Rat := ((433435124264490219708098405520001724612353181855467977844607981089 : Rat) / 2790088359052140811818072495551745961295840559998328984466049911966176801)
def q11EdgeS003G010082P05LogP4 : Rat := ((3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681 : Rat) / 3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401)
def q11EdgeS003G010082P05LogP5 : Rat := ((24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649 : Rat) / 5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001)
def q11EdgeS003G010082P05LogP6 : Rat := ((187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921 : Rat) / 7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601)
theorem q11EdgeS003G010082P05LogH6_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 6 0 = q11EdgeS003G010082P05LogH6 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P05LogH5_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 5 1 = q11EdgeS003G010082P05LogH5 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1407794677900655253365601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH6)) = q11EdgeS003G010082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 5 0 q11EdgeS003G010082P05LogH6 q11EdgeS003G010082P05LogH5 q11EdgeS003G010082P05LogH6_exact hBridge32
theorem q11EdgeS003G010082P05LogH4_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 4 2 = q11EdgeS003G010082P05LogH4 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH4 = N3.frac (576068609245599298391036) (5161913818969069262340537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15485741456907207787021611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (1 : Int) * (15485741456907207787021611 : Int) = (7567888080441474392929 : Int) * 1407794677900655253365601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH5) = N3.frac (7567888080441474392929) (15485741456907207787021611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15485741456907207787021611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5161913818969069262340537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15485741456907207787021611 + (7567888080441474392929 : Int) * 9) * (5161913818969069262340537 : Int) = (576068609245599298391036 : Int) * 9 * 15485741456907207787021611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH5)) = N3.frac (576068609245599298391036) (5161913818969069262340537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5161913818969069262340537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5161913818969069262340537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (576068609245599298391036 : Int) * 5161913818969069262340537 = (576068609245599298391036 : Int) * 5161913818969069262340537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH5)) = q11EdgeS003G010082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 4 1 q11EdgeS003G010082P05LogH5 q11EdgeS003G010082P05LogH4 q11EdgeS003G010082P05LogH5_exact hBridge32
theorem q11EdgeS003G010082P05LogH3_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 3 3 = q11EdgeS003G010082P05LogH3 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH3 = N3.frac (7297432161456486011478422951229509371883711358845) (50868403614885514935496160757888095906902765674159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH4 = N3.frac (576068609245599298391036) (5161913818969069262340537) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5161913818969069262340537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7266914802126502133642308679698299415271823667737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (576068609245599298391036 : Int) * (7266914802126502133642308679698299415271823667737 : Int) = (4359622761426268262302038790172850944555384444 : Int) * 1407794677900655253365601 * 5161913818969069262340537 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH4) = N3.frac (4359622761426268262302038790172850944555384444) (7266914802126502133642308679698299415271823667737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7266914802126502133642308679698299415271823667737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50868403614885514935496160757888095906902765674159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7266914802126502133642308679698299415271823667737 + (4359622761426268262302038790172850944555384444 : Int) * 7) * (50868403614885514935496160757888095906902765674159 : Int) = (7297432161456486011478422951229509371883711358845 : Int) * 7 * 7266914802126502133642308679698299415271823667737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH4)) = N3.frac (7297432161456486011478422951229509371883711358845) (50868403614885514935496160757888095906902765674159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50868403614885514935496160757888095906902765674159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50868403614885514935496160757888095906902765674159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7297432161456486011478422951229509371883711358845 : Int) * 50868403614885514935496160757888095906902765674159 = (7297432161456486011478422951229509371883711358845 : Int) * 50868403614885514935496160757888095906902765674159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH4)) = q11EdgeS003G010082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 3 2 q11EdgeS003G010082P05LogH4 q11EdgeS003G010082P05LogH3 q11EdgeS003G010082P05LogH4_exact hBridge32
theorem q11EdgeS003G010082P05LogH2_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 2 4 = q11EdgeS003G010082P05LogH2 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH2 = N3.frac (10269771233100123551922247147526050840907060654205444292309513647244748512) (51151619915955914883331329085115342623757076933302698048544248386046574685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH3 = N3.frac (7297432161456486011478422951229509371883711358845) (50868403614885514935496160757888095906902765674159) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50868403614885514935496160757888095906902765674159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10230323983191182976666265817023068524751415386660539609708849677209314937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (7297432161456486011478422951229509371883711358845 : Int) * (10230323983191182976666265817023068524751415386660539609708849677209314937 : Int) = (7889449981788115051196266100596463231129053508980936520132794007086715 : Int) * 1407794677900655253365601 * 50868403614885514935496160757888095906902765674159 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH3) = N3.frac (7889449981788115051196266100596463231129053508980936520132794007086715) (10230323983191182976666265817023068524751415386660539609708849677209314937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10230323983191182976666265817023068524751415386660539609708849677209314937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51151619915955914883331329085115342623757076933302698048544248386046574685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10230323983191182976666265817023068524751415386660539609708849677209314937 + (7889449981788115051196266100596463231129053508980936520132794007086715 : Int) * 5) * (51151619915955914883331329085115342623757076933302698048544248386046574685 : Int) = (10269771233100123551922247147526050840907060654205444292309513647244748512 : Int) * 5 * 10230323983191182976666265817023068524751415386660539609708849677209314937 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH3)) = N3.frac (10269771233100123551922247147526050840907060654205444292309513647244748512) (51151619915955914883331329085115342623757076933302698048544248386046574685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51151619915955914883331329085115342623757076933302698048544248386046574685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51151619915955914883331329085115342623757076933302698048544248386046574685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10269771233100123551922247147526050840907060654205444292309513647244748512 : Int) * 51151619915955914883331329085115342623757076933302698048544248386046574685 = (10269771233100123551922247147526050840907060654205444292309513647244748512 : Int) * 51151619915955914883331329085115342623757076933302698048544248386046574685 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH3)) = q11EdgeS003G010082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 2 3 q11EdgeS003G010082P05LogH3 q11EdgeS003G010082P05LogH2 q11EdgeS003G010082P05LogH3_exact hBridge32
theorem q11EdgeS003G010082P05LogH1_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 1 5 = q11EdgeS003G010082P05LogH1 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH1 = N3.frac (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543) (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH2 = N3.frac (10269771233100123551922247147526050840907060654205444292309513647244748512) (51151619915955914883331329085115342623757076933302698048544248386046574685) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51151619915955914883331329085115342623757076933302698048544248386046574685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (10269771233100123551922247147526050840907060654205444292309513647244748512 : Int) * (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) = (77720479303839167495772220070336170918838085912000618292898334111374927667351152962818476071648 : Int) * 1407794677900655253365601 * 51151619915955914883331329085115342623757076933302698048544248386046574685 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH2) = N3.frac (77720479303839167495772220070336170918838085912000618292898334111374927667351152962818476071648) (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 + (77720479303839167495772220070336170918838085912000618292898334111374927667351152962818476071648 : Int) * 3) * (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) = (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543 : Int) * 3 * 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH2)) = N3.frac (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543) (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543 : Int) * 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 = (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543 : Int) * 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH2)) = q11EdgeS003G010082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 1 4 q11EdgeS003G010082P05LogH2 q11EdgeS003G010082P05LogH1 q11EdgeS003G010082P05LogH2_exact hBridge32
theorem q11EdgeS003G010082P05LogH0_exact : hsum (q11EdgeS003G010082P05LogY ^ 2) 0 6 = q11EdgeS003G010082P05LogH0 := by
  have hBridge1 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt2 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge6 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge8 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P05LogH0 = N3.frac (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132) (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P05LogH1 = N3.frac (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543) (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685) := rfl
  have hInt19 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7567888080441474392929 : Int) * (24081379907197139012457478140852769968918191865115964170616664066520986573234483450259179828208543 : Int) * (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) = (182245187960260047117902395632470526613417218887560314017033354772798008105759775368630573513647949106235249030536592447 : Int) * 1407794677900655253365601 * 72010978283679899534885117762347301393998061337611890656971297197228834936701396891889084056410685 := rfl
  have hBridge23 : ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH1) = N3.frac (182245187960260047117902395632470526613417218887560314017033354772798008105759775368630573513647949106235249030536592447) (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 + (182245187960260047117902395632470526613417218887560314017033354772798008105759775368630573513647949106235249030536592447 : Int) * 1) * (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) = (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132 : Int) * 1 * 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH1)) = N3.frac (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132) (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132 : Int) * 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 = (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132 : Int) * 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P05LogY ^ 2) * q11EdgeS003G010082P05LogH1)) = q11EdgeS003G010082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 0 5 q11EdgeS003G010082P05LogH1 q11EdgeS003G010082P05LogH0 q11EdgeS003G010082P05LogH1_exact hBridge32
theorem q11EdgeS003G010082P05LogP0_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P05LogP0 := by
  have hBridge1 : q11EdgeS003G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P05LogP1_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P05LogP1 := by
  have hBridge1 : q11EdgeS003G010082P05LogP1 = N3.frac (7567888080441474392929) (1407794677900655253365601) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7567888080441474392929 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP0 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7567888080441474392929 : Int) * 1407794677900655253365601 = (7567888080441474392929 : Int) * 1407794677900655253365601 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP0 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 0 q11EdgeS003G010082P05LogP0 q11EdgeS003G010082P05LogP1 q11EdgeS003G010082P05LogP0_exact hBridge19
theorem q11EdgeS003G010082P05LogP2_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P05LogP2 := by
  have hBridge1 : q11EdgeS003G010082P05LogP2 = N3.frac (57272929998088143991940130412252029085199041) (1981885855125409672811538730826808931437770091201) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP1 = N3.frac (7567888080441474392929) (1407794677900655253365601) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1981885855125409672811538730826808931437770091201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7567888080441474392929 : Int) * (7567888080441474392929 : Int) * (1981885855125409672811538730826808931437770091201 : Int) = (57272929998088143991940130412252029085199041 : Int) * 1407794677900655253365601 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP1 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (57272929998088143991940130412252029085199041) (1981885855125409672811538730826808931437770091201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1981885855125409672811538730826808931437770091201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1981885855125409672811538730826808931437770091201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57272929998088143991940130412252029085199041 : Int) * 1981885855125409672811538730826808931437770091201 = (57272929998088143991940130412252029085199041 : Int) * 1981885855125409672811538730826808931437770091201 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP1 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 1 q11EdgeS003G010082P05LogP1 q11EdgeS003G010082P05LogP2 q11EdgeS003G010082P05LogP1_exact hBridge19
theorem q11EdgeS003G010082P05LogP3_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P05LogP3 := by
  have hBridge1 : q11EdgeS003G010082P05LogP3 = N3.frac (433435124264490219708098405520001724612353181855467977844607981089) (2790088359052140811818072495551745961295840559998328984466049911966176801) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP2 = N3.frac (57272929998088143991940130412252029085199041) (1981885855125409672811538730826808931437770091201) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (1981885855125409672811538730826808931437770091201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2790088359052140811818072495551745961295840559998328984466049911966176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57272929998088143991940130412252029085199041 : Int) * (7567888080441474392929 : Int) * (2790088359052140811818072495551745961295840559998328984466049911966176801 : Int) = (433435124264490219708098405520001724612353181855467977844607981089 : Int) * 1981885855125409672811538730826808931437770091201 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP2 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (433435124264490219708098405520001724612353181855467977844607981089) (2790088359052140811818072495551745961295840559998328984466049911966176801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2790088359052140811818072495551745961295840559998328984466049911966176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2790088359052140811818072495551745961295840559998328984466049911966176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (433435124264490219708098405520001724612353181855467977844607981089 : Int) * 2790088359052140811818072495551745961295840559998328984466049911966176801 = (433435124264490219708098405520001724612353181855467977844607981089 : Int) * 2790088359052140811818072495551745961295840559998328984466049911966176801 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP2 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 2 q11EdgeS003G010082P05LogP2 q11EdgeS003G010082P05LogP3 q11EdgeS003G010082P05LogP2_exact hBridge19
theorem q11EdgeS003G010082P05LogP4_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P05LogP4 := by
  have hBridge1 : q11EdgeS003G010082P05LogP4 = N3.frac (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681) (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP3 = N3.frac (433435124264490219708098405520001724612353181855467977844607981089) (2790088359052140811818072495551745961295840559998328984466049911966176801) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (2790088359052140811818072495551745961295840559998328984466049911966176801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433435124264490219708098405520001724612353181855467977844607981089 : Int) * (7567888080441474392929 : Int) * (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 : Int) = (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681 : Int) * 2790088359052140811818072495551745961295840559998328984466049911966176801 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP3 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681) (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681 : Int) * 3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 = (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681 : Int) * 3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP3 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 3 q11EdgeS003G010082P05LogP3 q11EdgeS003G010082P05LogP4 q11EdgeS003G010082P05LogP3_exact hBridge19
theorem q11EdgeS003G010082P05LogP5_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P05LogP5 := by
  have hBridge1 : q11EdgeS003G010082P05LogP5 = N3.frac (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649) (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP4 = N3.frac (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681) (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3280188510565904809364270499979117828435205889654340051165697095694456049467254587319681 : Int) * (7567888080441474392929 : Int) * (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 : Int) = (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649 : Int) * 3927871542746176338266460968855307348763530618415194035834798028939754632910985285012131857622401 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP4 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649) (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649 : Int) * 5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 = (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649 : Int) * 5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP4 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 4 q11EdgeS003G010082P05LogP4 q11EdgeS003G010082P05LogP5 q11EdgeS003G010082P05LogP4_exact hBridge19
theorem q11EdgeS003G010082P05LogP6_exact : (q11EdgeS003G010082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P05LogP6 := by
  have hBridge1 : q11EdgeS003G010082P05LogP6 = N3.frac (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921) (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601) := rfl
  have hBridge2 : q11EdgeS003G010082P05LogP5 = N3.frac (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649) (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001) := rfl
  have hBridge3 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hInt4 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge8 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge10 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge9.trans hBridge8
  have hInt11 : (5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24824099530712784292597298622647298856131504055146268687629744291135200182957934745811360802103726590728935649 : Int) * (7567888080441474392929 : Int) * (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 : Int) = (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921 : Int) * 5529636653355503150634466688206302269553839293599274467887654517523572965552048123906175921481705861241460970401060428001 * 1407794677900655253365601 := rfl
  have hBridge15 : (q11EdgeS003G010082P05LogP5 * (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921) (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921 : Int) * 7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 = (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921 : Int) * 7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 := rfl
  have hBridge19 : (q11EdgeS003G010082P05LogP5 * (q11EdgeS003G010082P05LogY ^ 2)) = q11EdgeS003G010082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05LogY ^ 2) 5 q11EdgeS003G010082P05LogP5 q11EdgeS003G010082P05LogP6 q11EdgeS003G010082P05LogP5_exact hBridge19
def q11EdgeS003G010082P05LogPositive : QI := ⟨((230910961387 : Rat) / 274877906944), ((461821922775 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P05LogPositive_exact : logPos q11EdgeS003G010082P05LogArgument q11EdgeS003G010082P05LogK = q11EdgeS003G010082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P05LogArgument q11EdgeS003G010082P05LogK q11EdgeS003G010082P05LogDown q11EdgeS003G010082P05LogUp q11EdgeS003G010082P05LogY q11EdgeS003G010082P05LogH0 q11EdgeS003G010082P05LogP6 q11EdgeS003G010082P05LogPositive
    q11EdgeS003G010082P05LogDown_exact q11EdgeS003G010082P05LogUp_exact q11EdgeS003G010082P05LogY_exact q11EdgeS003G010082P05LogH0_exact q11EdgeS003G010082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05LogDown = N3.frac (636749423311) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082P05LogUp = N3.frac (1273498846623) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P05LogY = N3.frac (86993609423) (1186505237199) := rfl
  have hBridge7 : q11EdgeS003G010082P05LogH0 = N3.frac (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132) (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685) := rfl
  have hBridge8 : q11EdgeS003G010082P05LogP6 = N3.frac (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921) (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (636749423311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636749423310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1186505237199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186505237198 rfl
  have hInt15 : (0 : Int) * 1186505237199 ≤ (86993609423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86993609423 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G010082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86993609423 : Int) * (101558917166144484475416458346081345468433804268207592225290699509371635709893308713648522467344922071866353039716644439132 : Int) * (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) = (8834976773374383281240066422624949130267261344038481614330190535752733805101097835236302112825244422542313452992538572930014105140836 : Int) * 1186505237199 * 101376671978184224428298555950448874941820387049320031911273666154598837701787548938279891893831274122760117790686107846685 := rfl
  have hBridge21 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0) = N3.frac (8834976773374383281240066422624949130267261344038481614330190535752733805101097835236302112825244422542313452992538572930014105140836) (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8834976773374383281240066422624949130267261344038481614330190535752733805101097835236302112825244422542313452992538572930014105140836 : Int) * (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) = (17669953546748766562480132845249898260534522688076963228660381071505467610202195670472604225650488845084626905985077145860028210281672 : Int) * 1 * 120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) = N3.frac (17669953546748766562480132845249898260534522688076963228660381071505467610202195670472604225650488845084626905985077145860028210281672) (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9236460424852068545542229094582096224916264064911291295372631193112749815425939393300297358416759750642374200421446850966395523130758633732369311450516563599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86993609423 : Int) * (187866006946174078421888828722766630175613788564805401319727785981500994025873589441277871316270697825216679811884815625236581625921 : Int) * (9236460424852068545542229094582096224916264064911291295372631193112749815425939393300297358416759750642374200421446850966395523130758633732369311450516563599 : Int) = (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 1186505237199 * 7784593051318267825167546055571059025892545064896898409103396489855673442716258637297326897171202033308265116231511494657081514166127032790593601 := rfl
  have hBridge31 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) = N3.frac (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583) (9236460424852068545542229094582096224916264064911291295372631193112749815425939393300297358416759750642374200421446850966395523130758633732369311450516563599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1186505237199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (86993609423 : Int) * (86993609423 : Int) * (1407794677900655253365601 : Int) = (7567888080441474392929 : Int) * 1186505237199 * 1186505237199 := rfl
  have hBridge36 : (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) = N3.frac (7567888080441474392929) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G010082P05LogY ^ 2) = (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogY) := pow_two q11EdgeS003G010082P05LogY
  have hBridge38 : (q11EdgeS003G010082P05LogY ^ 2) = N3.frac (7567888080441474392929) (1407794677900655253365601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1407794677900655253365601 - (7567888080441474392929 : Int) * 1) * (1407794677900655253365601 : Int) = (1400226789820213778972672 : Int) * 1 * 1407794677900655253365601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2)) = N3.frac (1400226789820213778972672) (1407794677900655253365601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9236460424852068545542229094582096224916264064911291295372631193112749815425939393300297358416759750642374200421446850966395523130758633732369311450516563599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1407794677900655253365601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9186807943668558858179302931582894389736514816372067611470061804099918014999168557885584633358525150123910735215123435838943839215766255742017821518990409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1400226789820213778972672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 1407794677900655253365601 * (9186807943668558858179302931582894389736514816372067611470061804099918014999168557885584633358525150123910735215123435838943839215766255742017821518990409728 : Int) = (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 9236460424852068545542229094582096224916264064911291295372631193112749815425939393300297358416759750642374200421446850966395523130758633732369311450516563599 * (1400226789820213778972672 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))) = N3.frac (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583) (9186807943668558858179302931582894389736514816372067611470061804099918014999168557885584633358525150123910735215123435838943839215766255742017821518990409728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9186807943668558858179302931582894389736514816372067611470061804099918014999168557885584633358525150123910735215123435838943839215766255742017821518990409728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * (4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 : Int) = (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 1 * 9186807943668558858179302931582894389736514816372067611470061804099918014999168557885584633358525150123910735215123435838943839215766255742017821518990409728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2)))) = N3.frac (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583) (4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G010082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G010082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G010082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273498846623 : Int) * 549755813888 - (636749423311 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273498846622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (636749423311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1273498846622 : Int) = (1 : Int) * 1099511627776 * (636749423311 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) / q11EdgeS003G010082P05LogDown) = N3.frac (1) (1273498846622) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((17669953546748766562480132845249898260534522688076963228660381071505467610202195670472604225650488845084626905985077145860028210281672 : Int) * 4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 - (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315) * (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) = (37112913496553590376701980804207294994800995520896278363484538964647075480128783459559479239525082477547748111624645395559231157864607046976506455304699754311 : Int) * 120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 * 4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) = N3.frac (37112913496553590376701980804207294994800995520896278363484538964647075480128783459559479239525082477547748111624645395559231157864607046976506455304699754311) (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G010082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((37112913496553590376701980804207294994800995520896278363484538964647075480128783459559479239525082477547748111624645395559231157864607046976506455304699754311 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) * (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Int) = (20239609639195611723016339624479780678614877477507615269464254430837448537844505025749423431464333530991052843114578244181975993278022678583732874210394752539791694288875159 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogK : Rat) * L2.lo)) = N3.frac (20239609639195611723016339624479780678614877477507615269464254430837448537844505025749423431464333530991052843114578244181975993278022678583732874210394752539791694288875159) (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((17669953546748766562480132845249898260534522688076963228660381071505467610202195670472604225650488845084626905985077145860028210281672 : Int) * 4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 + (16343142032134072762400768979835304173475231821699984806409167758355232177573103396225583931300507991546555363899956763966198723937029766653583 : Int) * 120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315) * (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) = (37112913496555388122325515552211159079388777404355360638984925962975780488582202535099012280898667291780191167503715516649260153108643328836139528579031648441 : Int) * 120283952231920689758618228295976515253367285660807452174548010582964632132049139779318603742542353227909884203815200223585081050835315 * 4593403971834279429089651465791447194868257408186033805735030902049959007499584278942792316679262575061955367607561717919471919607883127871008910759495204864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) = N3.frac (37112913496555388122325515552211159079388777404355360638984925962975780488582202535099012280898667291780191167503715516649260153108643328836139528579031648441) (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273498846622 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((37112913496555388122325515552211159079388777404355360638984925962975780488582202535099012280898667291780191167503715516649260153108643328836139528579031648441 : Int) * 1273498846622 + (1 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) * (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) = (37112913496753768528496290171006305610466158885851907574968077741296203319571909411156031855484436018911814570131076663692024933929631416255088773279265212601 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 * 1273498846622 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) / q11EdgeS003G010082P05LogDown)) = N3.frac (37112913496753768528496290171006305610466158885851907574968077741296203319571909411156031855484436018911814570131076663692024933929631416255088773279265212601) (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G010082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((37112913496753768528496290171006305610466158885851907574968077741296203319571909411156031855484436018911814570131076663692024933929631416255088773279265212601 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520) * (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Int) = (20239609639214702199247623440364360907827170548832360333932761523704285056967444388390691242416694702399317006696787898967246810203399595828086480773295203277068295135334761 : Int) * 252637218450885368599930830618529595717754157450231859315426699612747745412477135341853577417359441628407545218415894485570955578433572032905490091772236267520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) / q11EdgeS003G010082P05LogDown)) + ((q11EdgeS003G010082P05LogK : Rat) * L2.hi)) = N3.frac (20239609639214702199247623440364360907827170548832360333932761523704285056967444388390691242416694702399317006696787898967246810203399595828086480773295203277068295135334761) (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (923643845548 : Int) * 24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 ≤ (20239609639195611723016339624479780678614877477507615269464254430837448537844505025749423431464333530991052843114578244181975993278022678583732874210394752539791694288875159 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22943306893903380472363792308535895886220300223744850923887340219372530357259405916652294438048628876516969072676448794428635893193434358823217364378179999526088840140816384 rfl
  have hInt114 : (20239609639195611723016339624479780678614877477507615269464254430837448537844505025749423431464333530991052843114578244181975993278022678583732874210394752539791694288875159 : Int) * 1099511627776 < ((923643845548 : Int)+1) * 24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1150055766589074876598117044580101019846037118539528969933107665449146413187098232007752846779503908174607429018792607775015113355787827542433775050172000473911159859183615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogK : Rat) * L2.lo))) = N3.frac (923643845548) 1099511627776 := root129_rdn_cert (923643845548 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((923643845550 : Int)-1) * 24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 < (20239609639214702199247623440364360907827170548832360333932761523704285056967444388390691242416694702399317006696787898967246810203399595828086480773295203277068295135334761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19840144829488831380901376115095440101990877423450764996683911883095664066257235340575119518979176850707869298837351058835450688320290469368517346936922717373105281785921535 rfl
  have hInt118 : (20239609639214702199247623440364360907827170548832360333932761523704285056967444388390691242416694702399317006696787898967246810203399595828086480773295203277068295135334761 : Int) * 1099511627776 ≤ (923643845550 : Int) * 24093362660492455348961909353115996906066337342284379893820447884821676770446504148660047284828132784691576501695241402203651006549222186365651139428352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4253217831003623968060533238020556804075459918833614897136536001726012704189268808084927765848955933983707202857890343368200318228931716997133792491429282626894718214078464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) / q11EdgeS003G010082P05LogDown)) + ((q11EdgeS003G010082P05LogK : Rat) * L2.hi))) = N3.frac (923643845550) 1099511627776 := root129_rup_cert (923643845550 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G010082P05LogPositive.lo = N3.frac (230910961387) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G010082P05LogPositive.hi = N3.frac (461821922775) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (923643845548 : Int) * 274877906944 = (230910961387 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogK : Rat) * L2.lo))) = q11EdgeS003G010082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (923643845550 : Int) * 549755813888 = (461821922775 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P05LogY * q11EdgeS003G010082P05LogP6) / ((1 : Rat) - (q11EdgeS003G010082P05LogY ^ 2))))) + ((q11EdgeS003G010082P05LogUp - q11EdgeS003G010082P05LogDown) / q11EdgeS003G010082P05LogDown)) + ((q11EdgeS003G010082P05LogK : Rat) * L2.hi))) = q11EdgeS003G010082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G010082P05LogValue : QI := ⟨((230910961387 : Rat) / 274877906944), ((461821922775 : Rat) / 549755813888)⟩
theorem q11EdgeS003G010082P05LogValue_exact : logI q11EdgeS003G010082P05LogArgument = q11EdgeS003G010082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P05LogArgument q11EdgeS003G010082P05LogK q11EdgeS003G010082P05LogPositive q11EdgeS003G010082P05LogValue q11EdgeS003G010082P05LogK_exact q11EdgeS003G010082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05LogArgument = N3.frac (57838615104177278549152771137816194548889) (24968310733120700221719554790310506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24968310733120700221719554790310506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24968310733120700221719554790310506249999 rfl
  have hInt7 : (0 : Int) * 24968310733120700221719554790310506250000 < (57838615104177278549152771137816194548889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57838615104177278549152771137816194548888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P05LogPositive.lo = N3.frac (230910961387) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G010082P05LogPositive.hi = N3.frac (461821922775) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G010082P05LogValue.lo = N3.frac (230910961387) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G010082P05LogValue.hi = N3.frac (461821922775) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230910961387 : Int) * 274877906944 = (230910961387 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G010082P05LogPositive.lo = q11EdgeS003G010082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (461821922775 : Int) * 549755813888 = (461821922775 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G010082P05LogPositive.hi = q11EdgeS003G010082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P05AtanMagnitude : Rat := ((237473165275854062917 : Rat) / 38014614006250000000)
def q11EdgeS003G010082P05AtanReduced : Rat := ((38014614006250000000 : Rat) / 237473165275854062917)
def q11EdgeS003G010082P05AtanRatio : Rat := ((-85414709250854062917 : Rat) / 987907275109666251668)
def q11EdgeS003G010082P05AtanDown : Rat := ((-95064049401 : Rat) / 1099511627776)
def q11EdgeS003G010082P05AtanUp : Rat := ((-11883006175 : Rat) / 137438953472)
def q11EdgeS003G010082P05AtanIndex : Nat := 1
theorem q11EdgeS003G010082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P05AtanArgument = q11EdgeS003G010082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P05AtanArgument = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38014614006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38014614006249999999 rfl
  have hInt5 : (0 : Int) * 38014614006250000000 ≤ (237473165275854062917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237473165275854062917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P05AtanMagnitude = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hInt8 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (237473165275854062917 : Int) * 38014614006250000000 = (237473165275854062917 : Int) * 38014614006250000000 := rfl
  have hBridge11 : q11EdgeS003G010082P05AtanArgument = q11EdgeS003G010082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P05AtanMagnitude = q11EdgeS003G010082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P05AtanMagnitude = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (38014614006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38014614006249999999 rfl
  have hInt5 : (1 : Int) * 38014614006250000000 < (237473165275854062917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199458551269604062916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (38014614006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 38014614006250000000 * (237473165275854062917 : Int) = (38014614006250000000 : Int) * 1 * (237473165275854062917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P05AtanMagnitude) = N3.frac (38014614006250000000) (237473165275854062917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P05AtanReduced = N3.frac (38014614006250000000) (237473165275854062917) := rfl
  have hInt14 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (38014614006250000000 : Int) * 237473165275854062917 = (38014614006250000000 : Int) * 237473165275854062917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P05AtanMagnitude) = q11EdgeS003G010082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P05AtanIndex_exact : atIdx q11EdgeS003G010082P05AtanReduced = q11EdgeS003G010082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P05AtanReduced = N3.frac (38014614006250000000) (237473165275854062917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (237473165275854062917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237473165275854062916 rfl
  have hInt12 : (1 : Int) * 237473165275854062917 ≤ (38014614006250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66643746774145937083 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G010082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (237473165275854062917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237473165275854062916 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (38014614006250000000 : Int) * 8 < (3 : Int) * 237473165275854062917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408302583777562188750 rfl
  have hBridge25 : q11EdgeS003G010082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G010082P05AtanIndex]
theorem q11EdgeS003G010082P05AtanRatio_exact : (q11EdgeS003G010082P05AtanReduced - (q11EdgeS003G010082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P05AtanReduced * ((q11EdgeS003G010082P05AtanIndex : Rat) / 4)) = q11EdgeS003G010082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P05AtanReduced = N3.frac (38014614006250000000) (237473165275854062917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G010082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G010082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G010082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (949892661103416251668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38014614006250000000 : Int) * 4 - (1 : Int) * 237473165275854062917) * (949892661103416251668 : Int) = (-85414709250854062917 : Int) * 237473165275854062917 * 4 := rfl
  have hBridge16 : (q11EdgeS003G010082P05AtanReduced - ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-85414709250854062917) (949892661103416251668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38014614006250000000 : Int) * (1 : Int) * (237473165275854062917 : Int) = (9503653501562500000 : Int) * 237473165275854062917 * 4 := rfl
  have hBridge22 : (q11EdgeS003G010082P05AtanReduced * ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (9503653501562500000) (237473165275854062917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 237473165275854062917 + (9503653501562500000 : Int) * 1) * (237473165275854062917 : Int) = (246976818777416562917 : Int) * 1 * 237473165275854062917 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P05AtanReduced * ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (246976818777416562917) (237473165275854062917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (949892661103416251668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (237473165275854062917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987907275109666251668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246976818777416562917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-85414709250854062917 : Int) * 237473165275854062917 * (987907275109666251668 : Int) = (-85414709250854062917 : Int) * 949892661103416251668 * (246976818777416562917 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P05AtanReduced - ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P05AtanReduced * ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-85414709250854062917) (987907275109666251668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P05AtanRatio = N3.frac (-85414709250854062917) (987907275109666251668) := rfl
  have hInt35 : (987907275109666251668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (987907275109666251668 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-85414709250854062917 : Int) * 987907275109666251668 = (-85414709250854062917 : Int) * 987907275109666251668 := rfl
  have hBridge38 : ((q11EdgeS003G010082P05AtanReduced - ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P05AtanReduced * ((q11EdgeS003G010082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P05AtanDown_exact : rdn q11EdgeS003G010082P05AtanRatio = q11EdgeS003G010082P05AtanDown := by
  have hBridge1 : q11EdgeS003G010082P05AtanRatio = N3.frac (-85414709250854062917) (987907275109666251668) := rfl
  have hInt2 : 0 < (987907275109666251668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-95064049401 : Int) * 987907275109666251668 ≤ (-85414709250854062917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212294005095461868276 rfl
  have hInt4 : (-85414709250854062917 : Int) * 1099511627776 < ((-95064049401 : Int)+1) * 987907275109666251668 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775613270014204383391 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P05AtanRatio) = N3.frac (-95064049401) 1099511627776 := root129_rdn_cert (-95064049401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95064049401 : Int) * 1099511627776 = (-95064049401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P05AtanRatio) = q11EdgeS003G010082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P05AtanUp_exact : rup q11EdgeS003G010082P05AtanRatio = q11EdgeS003G010082P05AtanUp := by
  have hBridge1 : q11EdgeS003G010082P05AtanRatio = N3.frac (-85414709250854062917) (987907275109666251668) := rfl
  have hInt2 : 0 < (987907275109666251668 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-95064049400 : Int)-1) * 987907275109666251668 < (-85414709250854062917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212294005095461868275 rfl
  have hInt4 : (-85414709250854062917 : Int) * 1099511627776 ≤ (-95064049400 : Int) * 987907275109666251668 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775613270014204383392 rfl
  have hBridge5 : (rup q11EdgeS003G010082P05AtanRatio) = N3.frac (-95064049400) 1099511627776 := root129_rup_cert (-95064049400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P05AtanUp = N3.frac (-11883006175) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-95064049400 : Int) * 137438953472 = (-11883006175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P05AtanRatio) = q11EdgeS003G010082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P05AtanH0 : Rat := ((991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G010082P05AtanH1 : Rat := ((818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G010082P05AtanH2 : Rat := ((135324990346921260534142580682174164669420588584631141194285944137615973677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G010082P05AtanH3 : Rat := ((15983617929480510462975985464677441064982621627815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G010082P05AtanH4 : Rat := ((13216849454364279005638727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G010082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P05AtanP1 : Rat := ((9037173488515768458801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G010082P05AtanP2 : Rat := ((81670504661532264227912052038869958834357601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G010082P05AtanP3 : Rat := ((738070519520902862055875968353318040743769163682137222314669696401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G010082P05AtanP4 : Rat := ((6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G010082P05AtanP5 : Rat := ((60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G010082P05AtanP6 : Rat := ((544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G010082P05AtanH6_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 6 0 = q11EdgeS003G010082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P05AtanH5_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 5 1 = q11EdgeS003G010082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9037173488515768458801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH6)) = q11EdgeS003G010082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 5 0 q11EdgeS003G010082P05AtanH6 q11EdgeS003G010082P05AtanH5 q11EdgeS003G010082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f25d1ffe2e130122 : q11EdgeS003G010082P05AtanH4 = N3.frac (13216849454364279005638727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanH4_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 4 2 = q11EdgeS003G010082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH4 = N3.frac (13216849454364279005638727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f25d1ffe2e130122
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9037173488515768458801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9037173488515768458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH5) = N3.frac (-9037173488515768458801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9037173488515768458801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13216849454364279005638727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH5)) = N3.frac (13216849454364279005638727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13216849454364279005638727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13216849454364279005638727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH5)) = q11EdgeS003G010082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 4 1 q11EdgeS003G010082P05AtanH5 q11EdgeS003G010082P05AtanH4 q11EdgeS003G010082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f1ab180f25ec06a : q11EdgeS003G010082P05AtanH3 = N3.frac (15983617929480510462975985464677441064982621627815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanH3_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 3 3 = q11EdgeS003G010082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH3 = N3.frac (15983617929480510462975985464677441064982621627815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f1ab180f25ec06a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH4 = N3.frac (13216849454364279005638727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f25d1ffe2e130122
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9037173488515768458801 : Int) * (13216849454364279005638727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13271440165631662466363956457381735890376620703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH4) = N3.frac (-13271440165631662466363956457381735890376620703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13271440165631662466363956457381735890376620703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15983617929480510462975985464677441064982621627815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH4)) = N3.frac (15983617929480510462975985464677441064982621627815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15983617929480510462975985464677441064982621627815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15983617929480510462975985464677441064982621627815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH4)) = q11EdgeS003G010082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 3 2 q11EdgeS003G010082P05AtanH4 q11EdgeS003G010082P05AtanH3 q11EdgeS003G010082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d98b32ee1c9e1f73 : q11EdgeS003G010082P05AtanH2 = N3.frac (135324990346921260534142580682174164669420588584631141194285944137615973677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanH2_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 2 4 = q11EdgeS003G010082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH2 = N3.frac (135324990346921260534142580682174164669420588584631141194285944137615973677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d98b32ee1c9e1f73
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH3 = N3.frac (15983617929480510462975985464677441064982621627815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f1ab180f25ec06a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-9037173488515768458801 : Int) * (15983617929480510462975985464677441064982621627815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-144446728202866568754265375006112209859134294958303716215546672383149815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH3) = N3.frac (-144446728202866568754265375006112209859134294958303716215546672383149815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-144446728202866568754265375006112209859134294958303716215546672383149815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135324990346921260534142580682174164669420588584631141194285944137615973677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH3)) = N3.frac (135324990346921260534142580682174164669420588584631141194285944137615973677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135324990346921260534142580682174164669420588584631141194285944137615973677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135324990346921260534142580682174164669420588584631141194285944137615973677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH3)) = q11EdgeS003G010082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 2 3 q11EdgeS003G010082P05AtanH3 q11EdgeS003G010082P05AtanH2 q11EdgeS003G010082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2aa02984baa367ac : q11EdgeS003G010082P05AtanH1 = N3.frac (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanH1_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 1 5 = q11EdgeS003G010082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH1 = N3.frac (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aa02984baa367ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH2 = N3.frac (135324990346921260534142580682174164669420588584631141194285944137615973677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d98b32ee1c9e1f73
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9037173488515768458801 : Int) * (135324990346921260534142580682174164669420588584631141194285944137615973677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1222955415096849099831185829813840220027467791603790636088139089100358784754645647169785274981277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH2) = N3.frac (-1222955415096849099831185829813840220027467791603790636088139089100358784754645647169785274981277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1222955415096849099831185829813840220027467791603790636088139089100358784754645647169785274981277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH2)) = N3.frac (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH2)) = q11EdgeS003G010082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 1 4 q11EdgeS003G010082P05AtanH2 q11EdgeS003G010082P05AtanH1 q11EdgeS003G010082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4eb74dbd8bfb9d10 : q11EdgeS003G010082P05AtanH0 = N3.frac (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanH0_exact : hsum (-q11EdgeS003G010082P05AtanDown ^ 2) 0 6 = q11EdgeS003G010082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge8 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (-9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P05AtanH0 = N3.frac (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4eb74dbd8bfb9d10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P05AtanH1 = N3.frac (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2aa02984baa367ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-9037173488515768458801 : Int) * (818686142584259834422589799385836043461958837732499944521346601744253518071282674817331047645637929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2466202901059237757249839251130127587752495525796230898933192367078885130097099019462252351316723866484807908743599821043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH1) = N3.frac (-2466202901059237757249839251130127587752495525796230898933192367078885130097099019462252351316723866484807908743599821043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2466202901059237757249839251130127587752495525796230898933192367078885130097099019462252351316723866484807908743599821043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH1)) = N3.frac (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P05AtanDown ^ 2)) * q11EdgeS003G010082P05AtanH1)) = q11EdgeS003G010082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P05AtanDown ^ 2) 0 5 q11EdgeS003G010082P05AtanH1 q11EdgeS003G010082P05AtanH0 q11EdgeS003G010082P05AtanH1_exact hBridge33
theorem q11EdgeS003G010082P05AtanP0_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d55829c0d3e1e91 : q11EdgeS003G010082P05AtanP1 = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP1_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP1 = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d55829c0d3e1e91
  have hBridge2 : q11EdgeS003G010082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP0 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9037173488515768458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9037173488515768458801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP0 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 0 q11EdgeS003G010082P05AtanP0 q11EdgeS003G010082P05AtanP1 q11EdgeS003G010082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e0dc41ad0db627d : q11EdgeS003G010082P05AtanP2 = N3.frac (81670504661532264227912052038869958834357601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP2_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP2 = N3.frac (81670504661532264227912052038869958834357601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e0dc41ad0db627d
  have hBridge2 : q11EdgeS003G010082P05AtanP1 = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4d55829c0d3e1e91
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9037173488515768458801 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (81670504661532264227912052038869958834357601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP1 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (81670504661532264227912052038869958834357601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81670504661532264227912052038869958834357601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (81670504661532264227912052038869958834357601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP1 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 1 q11EdgeS003G010082P05AtanP1 q11EdgeS003G010082P05AtanP2 q11EdgeS003G010082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dacca0da6a5e8137 : q11EdgeS003G010082P05AtanP3 = N3.frac (738070519520902862055875968353318040743769163682137222314669696401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP3_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP3 = N3.frac (738070519520902862055875968353318040743769163682137222314669696401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dacca0da6a5e8137
  have hBridge2 : q11EdgeS003G010082P05AtanP2 = N3.frac (81670504661532264227912052038869958834357601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e0dc41ad0db627d
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81670504661532264227912052038869958834357601 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (738070519520902862055875968353318040743769163682137222314669696401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP2 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (738070519520902862055875968353318040743769163682137222314669696401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (738070519520902862055875968353318040743769163682137222314669696401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (738070519520902862055875968353318040743769163682137222314669696401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP2 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 2 q11EdgeS003G010082P05AtanP2 q11EdgeS003G010082P05AtanP3 q11EdgeS003G010082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40c57806d80ffa04 : q11EdgeS003G010082P05AtanP4 = N3.frac (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP4_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP4 = N3.frac (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40c57806d80ffa04
  have hBridge2 : q11EdgeS003G010082P05AtanP3 = N3.frac (738070519520902862055875968353318040743769163682137222314669696401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dacca0da6a5e8137
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (738070519520902862055875968353318040743769163682137222314669696401 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP3 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP3 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 3 q11EdgeS003G010082P05AtanP3 q11EdgeS003G010082P05AtanP4 q11EdgeS003G010082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_65cf4b68a665017d : q11EdgeS003G010082P05AtanP5 = N3.frac (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP5_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP5 = N3.frac (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65cf4b68a665017d
  have hBridge2 : q11EdgeS003G010082P05AtanP4 = N3.frac (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40c57806d80ffa04
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6670071331669363301134432929885521865185298782929145709976139591199158511854122346475201 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP4 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP4 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 4 q11EdgeS003G010082P05AtanP4 q11EdgeS003G010082P05AtanP5 q11EdgeS003G010082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_55a44e6248650621 : q11EdgeS003G010082P05AtanP6 = N3.frac (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanP6_exact : (q11EdgeS003G010082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P05AtanP6 = N3.frac (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55a44e6248650621
  have hBridge2 : q11EdgeS003G010082P05AtanP5 = N3.frac (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_65cf4b68a665017d
  have hBridge3 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95064049401 : Int) * (-95064049401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9037173488515768458801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P05AtanDown ^ 2) = (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanDown) := pow_two q11EdgeS003G010082P05AtanDown
  have hBridge10 : (q11EdgeS003G010082P05AtanDown ^ 2) = N3.frac (9037173488515768458801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60278591805071437217680098810210657202257050874216151044239372357390147878674036362181138098251096154536694001 : Int) * (9037173488515768458801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P05AtanP5 * (q11EdgeS003G010082P05AtanDown ^ 2)) = N3.frac (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P05AtanP5 * (q11EdgeS003G010082P05AtanDown ^ 2)) = q11EdgeS003G010082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P05AtanDown ^ 2) 5 q11EdgeS003G010082P05AtanP5 q11EdgeS003G010082P05AtanP6 q11EdgeS003G010082P05AtanP5_exact hBridge19
def q11EdgeS003G010082P05AtanSeries : QI := ⟨((-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281 : Rat) / (5005 * 2 ^ 520)), ((-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G010082P05AtanShifted : QI := ⟨((260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711 : Rat) / (477313995361328125 * 2 ^ 520)), ((260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G010082P05AtanPositive : QI := ⟨((2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G010082P05AtanValue : QI := ⟨((48518130123 : Rat) / 34359738368), ((776290081969 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7273868bd47417fe : q11EdgeS003G010082P05AtanSeries.lo = N3.frac (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fd21b55909d0230 : q11EdgeS003G010082P05AtanSeries.hi = N3.frac (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanSeries_exact : atser q11EdgeS003G010082P05AtanRatio = q11EdgeS003G010082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P05AtanRatio q11EdgeS003G010082P05AtanDown q11EdgeS003G010082P05AtanUp q11EdgeS003G010082P05AtanH0 q11EdgeS003G010082P05AtanP6 q11EdgeS003G010082P05AtanSeries
    q11EdgeS003G010082P05AtanDown_exact q11EdgeS003G010082P05AtanUp_exact q11EdgeS003G010082P05AtanH0_exact q11EdgeS003G010082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05AtanDown = N3.frac (-95064049401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P05AtanUp = N3.frac (-11883006175) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G010082P05AtanH0 = N3.frac (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4eb74dbd8bfb9d10
  have hBridge7 : q11EdgeS003G010082P05AtanP6 = N3.frac (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_55a44e6248650621
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-95064049401 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95064049400 rfl
  have hBridge11 : q11EdgeS003G010082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-95064049401 : Int) * (991700000162400569260279041970029444029184234713454821540870659901070449346386760912951208661536341236337913300764185128717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-94275017806410155738909688872883831428614934574530248234342967353386830969446179200281169560902949831848020806353101466127862431748517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) = N3.frac (-94275017806410155738909688872883831428614934574530248234342967353386830969446179200281169560902949831848020806353101466127862431748517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G010082P05AtanDown) = N3.frac (95064049401) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95064049401) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95064049401 : Int) * (544748091785855452763671357622324991075285418388886872666433484926995873131647120740296534345157543574444873926140093877097512352801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) = N3.frac (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat)) = N3.frac (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-94275017806410155738909688872883831428614934574530248234342967353386830969446179200281169560902949831848020806353101466127862431748517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) - (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat))) = N3.frac (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-94275017806410155738909688872883831428614934574530248234342967353386830969446179200281169560902949831848020806353101466127862431748517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (51785959508631045074570875919137440852057817123896095492562229405580524561910030462554961432377149907488837616065798709579175536800882004722201 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1481629541220356108168046444006767794965854673554653963950135107881924482683192985012269578258331484557447898963309705996774736121118952723625743540914365585511 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) + (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat))) = N3.frac (-1481629541220356108168046444006767794965854673554653963950135107881924482683192985012269578258331484557447898963309705996774736121118952723625743540914365585511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11883006175 : Int) * 1099511627776 - (-95064049401 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G010082P05AtanUp - q11EdgeS003G010082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1481629541220356108168046444006767794965854673554653963950135107881924482683192985012269578258331484557447898963309705996774736121118952723625743540914365585511 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) + (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P05AtanUp - q11EdgeS003G010082P05AtanDown)) = N3.frac (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G010082P05AtanSeries.lo = N3.frac (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7273868bd47417fe
  have hBridge53 : q11EdgeS003G010082P05AtanSeries.hi = N3.frac (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fd21b55909d0230
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) - (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat))) = q11EdgeS003G010082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G010082P05AtanDown * q11EdgeS003G010082P05AtanH0) + (((-q11EdgeS003G010082P05AtanDown) * q11EdgeS003G010082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P05AtanUp - q11EdgeS003G010082P05AtanDown)) = q11EdgeS003G010082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_26b1643c8d6578c8 : q11EdgeS003G010082P05AtanShifted.lo = N3.frac (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc88ca9bd167b7a8 : q11EdgeS003G010082P05AtanShifted.hi = N3.frac (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanShifted_exact : atanS q11EdgeS003G010082P05AtanReduced = q11EdgeS003G010082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P05AtanReduced q11EdgeS003G010082P05AtanRatio q11EdgeS003G010082P05AtanIndex q11EdgeS003G010082P05AtanSeries q11EdgeS003G010082P05AtanShifted
    q11EdgeS003G010082P05AtanIndex_exact q11EdgeS003G010082P05AtanRatio_exact q11EdgeS003G010082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G010082P05AtanSeries.lo = N3.frac (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7273868bd47417fe
  have hBridge9 : q11EdgeS003G010082P05AtanSeries.hi = N3.frac (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fd21b55909d0230
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1481629541220395983356868089911475214540312409384110048469320507875453755599835282016182248981787651877750829368738472401739106786125328688789080220058001680281 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G010082P05AtanSeries.lo) = N3.frac (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1481629541204731756673714902888702900830739876194382230246096927271874402100267999459476651329629352511615121647654772206512095973527235605350905672956383254631 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G010082P05AtanSeries.hi) = N3.frac (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G010082P05AtanShifted.lo = N3.frac (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26b1643c8d6578c8
  have hBridge21 : q11EdgeS003G010082P05AtanShifted.hi = N3.frac (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc88ca9bd167b7a8
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G010082P05AtanSeries.lo) = q11EdgeS003G010082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G010082P05AtanSeries.hi) = q11EdgeS003G010082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G010082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5f1733ff5d21ebb5 : q11EdgeS003G010082P05AtanPositive.lo = N3.frac (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe8b71a4400c5484 : q11EdgeS003G010082P05AtanPositive.hi = N3.frac (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G010082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P05AtanPositive_exact : atanP q11EdgeS003G010082P05AtanMagnitude = q11EdgeS003G010082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P05AtanMagnitude q11EdgeS003G010082P05AtanReduced q11EdgeS003G010082P05AtanShifted q11EdgeS003G010082P05AtanPositive
    q11EdgeS003G010082P05AtanReduced_exact q11EdgeS003G010082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05AtanMagnitude = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38014614006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38014614006249999999 rfl
  have hInt7 : (1 : Int) * 38014614006250000000 < (237473165275854062917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199458551269604062916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P05AtanShifted.lo = N3.frac (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26b1643c8d6578c8
  have hBridge24 : q11EdgeS003G010082P05AtanShifted.hi = N3.frac (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc88ca9bd167b7a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (260057178947149381955097792365792254496815838156707237457702686842883132520628960078578149053885012117397019843556945456500656111689865187986747974696029815552373873482955337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P05AtanShifted.hi) = N3.frac (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (260057178945655524884412262722568871992061109201521329018480627184756625994293570734369504064388440776167665106981410612780374620304171182219500765429348122672512708283958711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P05AtanShifted.lo) = N3.frac (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P05AtanPositive.lo = N3.frac (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f1733ff5d21ebb5
  have hBridge46 : q11EdgeS003G010082P05AtanPositive.hi = N3.frac (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe8b71a4400c5484
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P05AtanShifted.hi) = q11EdgeS003G010082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P05AtanShifted.lo) = q11EdgeS003G010082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P05AtanValue_exact : atanI q11EdgeS003G010082P05AtanArgument = q11EdgeS003G010082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P05AtanArgument q11EdgeS003G010082P05AtanMagnitude q11EdgeS003G010082P05AtanPositive q11EdgeS003G010082P05AtanValue
    q11EdgeS003G010082P05AtanMagnitude_exact q11EdgeS003G010082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05AtanArgument = N3.frac (237473165275854062917) (38014614006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (38014614006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38014614006249999999 rfl
  have hInt7 : (0 : Int) * 38014614006250000000 ≤ (237473165275854062917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237473165275854062917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P05AtanPositive.lo = N3.frac (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f1733ff5d21ebb5
  have hBridge10 : q11EdgeS003G010082P05AtanPositive.hi = N3.frac (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe8b71a4400c5484
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1552580163936 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42341546433118119231741184600928134643094769071901451716212348590403597248466410341584884767554997770353646837288176331053949127669685064535679030820638230328577462766665728 rfl
  have hInt13 : (2313428707548461388041898721841474240717565585613506824529828682787407662388782334655711400690546915825567071933982287255747034494947034301691448911816741755945950541199934903 : Int) * 1099511627776 < ((1552580163936 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1595990452818900886709860258661285241041334574972652475420174981141711367852073204377491796441560032883665138568555639209059287773545954158655249027662049769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P05AtanPositive.lo) = N3.frac (1552580163936) 1099511627776 := root129_rdn_cert (1552580163936 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1552580163938 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 46522775642058320194860725112964944496139051190823533254319375629312638482398043099508498103158788062626357442278498097658882383708905331846838370128456579257458715938258943 rfl
  have hInt17 : (2313428707549955245120775911480957718252028321785003799847472889165756938550799660648580620505546185240391810076603397252737409913361947385159262305589501644941766346691344969 : Int) * 1099511627776 ≤ (1552580163938 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1591809223609960685746740718149248431188290292853730393882067954102802326618141571619568183105956242591392427963565317442454354517506733891344089688354231420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G010082P05AtanPositive.hi) = N3.frac (1552580163938) 1099511627776 := root129_rup_cert (1552580163938 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P05AtanValue.lo = N3.frac (48518130123) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G010082P05AtanValue.hi = N3.frac (776290081969) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1552580163936 : Int) * 34359738368 = (48518130123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P05AtanPositive.lo) = q11EdgeS003G010082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1552580163938 : Int) * 549755813888 = (776290081969 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P05AtanPositive.hi) = q11EdgeS003G010082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P05 : EV := ⟨⟨((-584844805149 : Rat) / 1099511627776), ((-292422402573 : Rat) / 549755813888)⟩, ⟨((230910961387 : Rat) / 549755813888), ((461821922775 : Rat) / 1099511627776)⟩, ⟨((48518130123 : Rat) / 34359738368), ((776290081969 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082P05AtU_exact : edge q11EdgeS003G010082P05U q11EdgeS003G010082Y = q11EdgeS003G010082P05 := by
  refine q11Edge082_exact q11EdgeS003G010082P05U q11EdgeS003G010082Y q11EdgeS003G010082P05LogArgument q11EdgeS003G010082P05AtanArgument q11EdgeS003G010082P05LogValue q11EdgeS003G010082P05AtanValue q11EdgeS003G010082P05
    q11EdgeS003G010082P05LogArgument_exact q11EdgeS003G010082P05AtanArgument_exact q11EdgeS003G010082P05LogValue_exact q11EdgeS003G010082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P05U = N3.frac (237473165275854062917) (158013640971660102500) := rfl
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
  have hInt17 : 0 < (158013640971660102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158013640971660102499 rfl
  have hInt18 : (0 : Int) * 158013640971660102500 ≤ (237473165275854062917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 237473165275854062917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P05LogValue.lo = N3.frac (230910961387) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G010082P05LogValue.hi = N3.frac (461821922775) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (230910961387 : Int) * (549755813888 : Int) = (230910961387 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) = N3.frac (230910961387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (461821922775 : Int) * (1099511627776 : Int) = (461821922775 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) = N3.frac (461821922775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P05AtanValue.lo = N3.frac (48518130123) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G010082P05AtanValue.hi = N3.frac (776290081969) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((230910961387 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-318844852501 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) - (1 : Rat)) = N3.frac (-318844852501) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237473165275854062917 : Int) * (-318844852501 : Int) * (86868917797781222792385003520000 : Int) = (-75717096355325283667572438805417 : Int) * 158013640971660102500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75717096355325283667572438805417) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67866342029516580306550784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (48518130123 : Int) * (67866342029516580306550784 : Int) = (23054974861635697940859375 : Int) * 63205456388664041 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.lo) = N3.frac (23054974861635697940859375) (67866342029516580306550784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67866342029516580306550784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75717096355325283667572438805417 : Int) * 67866342029516580306550784 + (23054974861635697940859375 : Int) * 86868917797781222792385003520000) * (86868917797781222792385003520000 : Int) = (-46206728532431590303272438805417 : Int) * 86868917797781222792385003520000 * 67866342029516580306550784 := rfl
  have hBridge57 : ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.lo)) = N3.frac (-46206728532431590303272438805417) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((461821922775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-637689705001 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) - (1 : Rat)) = N3.frac (-637689705001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (237473165275854062917 : Int) * (-637689705001 : Int) * (173737835595562445584770007040000 : Int) = (-151434192710413094169869023547917 : Int) * 158013640971660102500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) - (1 : Rat))) = N3.frac (-151434192710413094169869023547917) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (776290081969 : Int) * (1085861472472265284904812544 : Int) = (368879597786646349728828125 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.hi) = N3.frac (368879597786646349728828125) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5990959848122842951198965760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-151434192710413094169869023547917 : Int) * 1085861472472265284904812544 + (368879597786646349728828125 : Int) * 173737835595562445584770007040000) * (5990959848122842951198965760000 : Int) = (-3186670933260333731491604260273 : Int) * 173737835595562445584770007040000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.hi)) = N3.frac (-3186670933260333731491604260273) (5990959848122842951198965760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86868917797781222792385003520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-584844805149 : Int) * 86868917797781222792385003520000 ≤ (-46206728532431590303272438805417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50255966827948374102684528017408 rfl
  have hInt80 : (-46206728532431590303272438805417 : Int) * 1099511627776 < ((-584844805149 : Int)+1) * 86868917797781222792385003520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36612950969832848689700475502591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.lo))) = N3.frac (-584844805149) 1099511627776 := root129_rdn_cert (-584844805149 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5990959848122842951198965760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-584844805146 : Int)-1) * 5990959848122842951198965760000 < (-3186670933260333731491604260273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3370199628307647244742166577151 rfl
  have hInt84 : (-3186670933260333731491604260273 : Int) * 1099511627776 ≤ (-584844805146 : Int) * 5990959848122842951198965760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2620760219815195706456799182848 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.hi))) = N3.frac (-584844805146) 1099511627776 := root129_rup_cert (-584844805146 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P05.g.lo = N3.frac (-584844805149) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-584844805149 : Int) * 1099511627776 = (-584844805149 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.lo))) = q11EdgeS003G010082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P05.g.hi = N3.frac (-292422402573) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-584844805146 : Int) * 549755813888 = (-292422402573 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P05AtanValue.hi))) = q11EdgeS003G010082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P05.l.lo = N3.frac (230910961387) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (230910961387 : Int) * 549755813888 = (230910961387 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.lo) = q11EdgeS003G010082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P05.l.hi = N3.frac (461821922775) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (461821922775 : Int) * 1099511627776 = (461821922775 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P05LogValue.hi) = q11EdgeS003G010082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P05.a.lo = N3.frac (48518130123) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (48518130123 : Int) * 34359738368 = (48518130123 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G010082P05AtanValue.lo = q11EdgeS003G010082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P05.a.hi = N3.frac (776290081969) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (776290081969 : Int) * 549755813888 = (776290081969 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082P05AtanValue.hi = q11EdgeS003G010082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P05_exact : edge (q11EdgeS003G010082X - pinnedEdge 5) q11EdgeS003G010082Y = q11EdgeS003G010082P05 := by
  rw [q11EdgeS003G010082P05U_exact]
  exact q11EdgeS003G010082P05AtU_exact

end Li2Lean.P0.Q11Data
end
