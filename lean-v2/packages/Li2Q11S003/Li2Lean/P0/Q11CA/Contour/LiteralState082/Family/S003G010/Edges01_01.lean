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
def q11EdgeS003G010082P01U : Rat := ((316479985761684114167 : Rat) / 158013640971660102500)
def q11EdgeS003G010082P01LogArgument : Rat := ((101604692265759958307822647264367490103889 : Rat) / 24968310733120700221719554790310506250000)
def q11EdgeS003G010082P01AtanArgument : Rat := ((45211426537383444881 : Rat) / 5430659143750000000)
theorem q11EdgeS003G010082P01U_exact : q11EdgeS003G010082X - pinnedEdge 1 = q11EdgeS003G010082P01U := by
  have hBridge1 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316027281943320205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751470202252113305209 : Int) * 32 - (12 : Int) * 316027281943320205000) * (158013640971660102500 : Int) = (316479985761684114167 : Int) * 316027281943320205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G010082X - pinnedEdge 1) = N3.frac (316479985761684114167) (158013640971660102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082P01U = N3.frac (316479985761684114167) (158013640971660102500) := rfl
  have hInt9 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (316479985761684114167 : Int) * 158013640971660102500 = (316479985761684114167 : Int) * 158013640971660102500 := rfl
  have hBridge12 : (q11EdgeS003G010082X - pinnedEdge 1) = q11EdgeS003G010082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G010082P01LogArgument_exact : q11EdgeS003G010082P01U ^ 2 + q11EdgeS003G010082Y ^ 2 = q11EdgeS003G010082P01LogArgument := by
  have hBridge1 : q11EdgeS003G010082P01U = N3.frac (316479985761684114167) (158013640971660102500) := rfl
  have hInt2 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316479985761684114167 : Int) * (316479985761684114167 : Int) * (24968310733120700221719554790310506250000 : Int) = (100159581387715779632783584764367490103889 : Int) * 158013640971660102500 * 158013640971660102500 := rfl
  have hBridge6 : (q11EdgeS003G010082P01U * q11EdgeS003G010082P01U) = N3.frac (100159581387715779632783584764367490103889) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01U ^ 2) = (q11EdgeS003G010082P01U * q11EdgeS003G010082P01U) := pow_two q11EdgeS003G010082P01U
  have hBridge8 : (q11EdgeS003G010082P01U ^ 2) = N3.frac (100159581387715779632783584764367490103889) (24968310733120700221719554790310506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((100159581387715779632783584764367490103889 : Int) * 3994929717299312035475128766449681 + (231217740487068588006250000000000 : Int) * 24968310733120700221719554790310506250000) * (24968310733120700221719554790310506250000 : Int) = (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 * 3994929717299312035475128766449681 := rfl
  have hBridge21 : ((q11EdgeS003G010082P01U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G010082P01LogArgument = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := rfl
  have hInt23 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 = (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 := rfl
  have hBridge26 : ((q11EdgeS003G010082P01U ^ 2) + (q11EdgeS003G010082Y ^ 2)) = q11EdgeS003G010082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G010082P01AtanArgument_exact : q11EdgeS003G010082P01U / q11EdgeS003G010082Y = q11EdgeS003G010082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G010082P01U = N3.frac (316479985761684114167) (158013640971660102500) := rfl
  have hBridge2 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := rfl
  have hInt3 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15205845602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (316479985761684114167 : Int) * 63205456388664041 * (5430659143750000000 : Int) = (45211426537383444881 : Int) * 158013640971660102500 * (15205845602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G010082P01U / q11EdgeS003G010082Y) = N3.frac (45211426537383444881) (5430659143750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G010082P01AtanArgument = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hInt10 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (45211426537383444881 : Int) * 5430659143750000000 = (45211426537383444881 : Int) * 5430659143750000000 := rfl
  have hBridge13 : (q11EdgeS003G010082P01U / q11EdgeS003G010082Y) = q11EdgeS003G010082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G010082P01LogK : Int := 2
def q11EdgeS003G010082P01LogDown : Rat := ((1118573276511 : Rat) / 1099511627776)
def q11EdgeS003G010082P01LogUp : Rat := ((34955414891 : Rat) / 34359738368)
def q11EdgeS003G010082P01LogY : Rat := ((19061648735 : Rat) / 2218084904287)
theorem q11EdgeS003G010082P01LogK_exact : logRed q11EdgeS003G010082P01LogArgument = q11EdgeS003G010082P01LogK := by
  have hBridge1 : q11EdgeS003G010082P01LogArgument = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := rfl
  have hInt2 : (24968310733120700221719554790310506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10095890623840022537553986173081729664991 : Int) * 101604692265759958307822647264367490103889 + (41083670855766660739753174949644826660041 : Int) * 24968310733120700221719554790310506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G010082P01LogArgument.num = (101604692265759958307822647264367490103889 : Int) ∧ q11EdgeS003G010082P01LogArgument.den = (24968310733120700221719554790310506250000 : Nat) := N3.canonical hInt2 (-10095890623840022537553986173081729664991) (41083670855766660739753174949644826660041) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101604692265759958307822647264367490103889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101604692265759958307822647264367490103889 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101604692265759958307822647264367490103889 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24968310733120700221719554790310506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24968310733120700221719554790310506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24968310733120700221719554790310506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101604692265759958307822647264367490103889 : Int) * 1 * (99873242932482800886878219161242025000000 : Int) = (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G010082P01LogArgument / pow2z (2 : Int)) = N3.frac (101604692265759958307822647264367490103889) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101604692265759958307822647264367490103889 : Int) * 3 ≤ (4 : Int) * 99873242932482800886878219161242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94678894932651328624044934851865629688333 rfl
  have hBridge42 : (q11EdgeS003G010082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99873242932482800886878219161242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99873242932482800886878219161242024999999 rfl
  have hInt45 : (2 : Int) * 99873242932482800886878219161242025000000 ≤ (101604692265759958307822647264367490103889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105067590932314273149711503470618420311667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G010082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G010082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G010082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101604692265759958307822647264367490103889 : Int) - (Nat.log2 24968310733120700221719554790310506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G010082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G010082P01LogDown_exact : rdn (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK) = q11EdgeS003G010082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogArgument = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := rfl
  have hInt10 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101604692265759958307822647264367490103889 : Int) * 1 * (99873242932482800886878219161242025000000 : Int) = (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK) = N3.frac (101604692265759958307822647264367490103889) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99873242932482800886878219161242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1118573276511 : Int) * 99873242932482800886878219161242025000000 ≤ (101604692265759958307822647264367490103889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38928808526187094530938322663990963020864 rfl
  have hInt18 : (101604692265759958307822647264367490103889 : Int) * 1099511627776 < ((1118573276511 : Int)+1) * 99873242932482800886878219161242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60944434406295706355939896497251061979135 rfl
  have hBridge19 : (rdn (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK)) = N3.frac (1118573276511) 1099511627776 := root129_rdn_cert (1118573276511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P01LogDown = N3.frac (1118573276511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1118573276511 : Int) * 1099511627776 = (1118573276511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK)) = q11EdgeS003G010082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P01LogUp_exact : rup (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK) = q11EdgeS003G010082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G010082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G010082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G010082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogArgument = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := rfl
  have hInt10 : (24968310733120700221719554790310506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99873242932482800886878219161242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101604692265759958307822647264367490103889 : Int) * 1 * (99873242932482800886878219161242025000000 : Int) = (101604692265759958307822647264367490103889 : Int) * 24968310733120700221719554790310506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK) = N3.frac (101604692265759958307822647264367490103889) (99873242932482800886878219161242025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99873242932482800886878219161242025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1118573276512 : Int)-1) * 99873242932482800886878219161242025000000 < (101604692265759958307822647264367490103889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38928808526187094530938322663990963020863 rfl
  have hInt18 : (101604692265759958307822647264367490103889 : Int) * 1099511627776 ≤ (1118573276512 : Int) * 99873242932482800886878219161242025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60944434406295706355939896497251061979136 rfl
  have hBridge19 : (rup (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK)) = N3.frac (1118573276512) 1099511627776 := root129_rup_cert (1118573276512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G010082P01LogUp = N3.frac (34955414891) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1118573276512 : Int) * 34359738368 = (34955414891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G010082P01LogArgument / pow2z q11EdgeS003G010082P01LogK)) = q11EdgeS003G010082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G010082P01LogY_exact : logCoordinate q11EdgeS003G010082P01LogDown = q11EdgeS003G010082P01LogY := by
  have hBridge1 : q11EdgeS003G010082P01LogDown = N3.frac (1118573276511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1118573276511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (19061648735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G010082P01LogDown - (1 : Rat)) = N3.frac (19061648735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1118573276511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2218084904287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G010082P01LogDown + (1 : Rat)) = N3.frac (2218084904287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19061648735 : Int) * 1099511627776 * (2218084904287 : Int) = (19061648735 : Int) * 1099511627776 * (2218084904287 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G010082P01LogDown - (1 : Rat)) / (q11EdgeS003G010082P01LogDown + (1 : Rat))) = N3.frac (19061648735) (2218084904287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G010082P01LogDown = ((q11EdgeS003G010082P01LogDown - (1 : Rat)) / (q11EdgeS003G010082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G010082P01LogDown = N3.frac (19061648735) (2218084904287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt23 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19061648735 : Int) * 2218084904287 = (19061648735 : Int) * 2218084904287 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G010082P01LogDown = q11EdgeS003G010082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G010082P01LogH0 : Rat := ((285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476 : Rat) / 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051)
def q11EdgeS003G010082P01LogH1 : Rat := ((19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113 : Rat) / 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179)
def q11EdgeS003G010082P01LogH2 : Rat := ((11790360981015763927989180056921543183826008553755728964447095153508896947616 : Rat) / 58948695081878905778781747024385778579591237798002441415873153328766385617455)
def q11EdgeS003G010082P01LogH3 : Rat := ((342353495243615749744336434893270752008963052121177 : Rat) / 2396336810997734363052922868258382739502850284115939)
def q11EdgeS003G010082P01LogH4 : Rat := ((54122177186957038204664084 : Rat) / 487070163619961125146858531)
def q11EdgeS003G010082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P01LogP1 : Rat := ((363346452496527100225 : Rat) / 4919900642625869950978369)
def q11EdgeS003G010082P01LogP2 : Rat := ((132020644541811024623743464657847195050625 : Rat) / 24205422333310448111645685537963462015180305900161)
def q11EdgeS003G010082P01LogP3 : Rat := ((47969232850572029255702724667979586470652193682136803323890625 : Rat) / 119088272892684658138953024291688441574931793531318063466410410765184617409)
def q11EdgeS003G010082P01LogP4 : Rat := ((17429450585235217087812126193671199676562156680188799059883917765975053496312890625 : Rat) / 585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921)
def q11EdgeS003G010082P01LogP5 : Rat := ((6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625 : Rat) / 2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849)
def q11EdgeS003G010082P01LogP6 : Rat := ((2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625 : Rat) / 14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281)
theorem q11EdgeS003G010082P01LogH6_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 6 0 = q11EdgeS003G010082P01LogH6 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G010082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G010082P01LogH5_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 5 1 = q11EdgeS003G010082P01LogH5 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4919900642625869950978369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH6)) = q11EdgeS003G010082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 5 0 q11EdgeS003G010082P01LogH6 q11EdgeS003G010082P01LogH5 q11EdgeS003G010082P01LogH6_exact hBridge32
theorem q11EdgeS003G010082P01LogH4_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 4 2 = q11EdgeS003G010082P01LogH4 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH4 = N3.frac (54122177186957038204664084) (487070163619961125146858531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54118907068884569460762059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (1 : Int) * (54118907068884569460762059 : Int) = (363346452496527100225 : Int) * 4919900642625869950978369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH5) = N3.frac (363346452496527100225) (54118907068884569460762059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54118907068884569460762059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (487070163619961125146858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54118907068884569460762059 + (363346452496527100225 : Int) * 9) * (487070163619961125146858531 : Int) = (54122177186957038204664084 : Int) * 9 * 54118907068884569460762059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH5)) = N3.frac (54122177186957038204664084) (487070163619961125146858531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487070163619961125146858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487070163619961125146858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54122177186957038204664084 : Int) * 487070163619961125146858531 = (54122177186957038204664084 : Int) * 487070163619961125146858531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH5)) = q11EdgeS003G010082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 4 1 q11EdgeS003G010082P01LogH5 q11EdgeS003G010082P01LogH4 q11EdgeS003G010082P01LogH5_exact hBridge32
theorem q11EdgeS003G010082P01LogH3_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 3 3 = q11EdgeS003G010082P01LogH3 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH3 = N3.frac (342353495243615749744336434893270752008963052121177) (2396336810997734363052922868258382739502850284115939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH4 = N3.frac (54122177186957038204664084) (487070163619961125146858531) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487070163619961125146858531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (54122177186957038204664084 : Int) * (2396336810997734363052922868258382739502850284115939 : Int) = (19665101082269308204596570644646365698725818900 : Int) * 4919900642625869950978369 * 487070163619961125146858531 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH4) = N3.frac (19665101082269308204596570644646365698725818900) (2396336810997734363052922868258382739502850284115939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2396336810997734363052922868258382739502850284115939 + (19665101082269308204596570644646365698725818900 : Int) * 7) * (2396336810997734363052922868258382739502850284115939 : Int) = (342353495243615749744336434893270752008963052121177 : Int) * 7 * 2396336810997734363052922868258382739502850284115939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH4)) = N3.frac (342353495243615749744336434893270752008963052121177) (2396336810997734363052922868258382739502850284115939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342353495243615749744336434893270752008963052121177 : Int) * 2396336810997734363052922868258382739502850284115939 = (342353495243615749744336434893270752008963052121177 : Int) * 2396336810997734363052922868258382739502850284115939 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH4)) = q11EdgeS003G010082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 3 2 q11EdgeS003G010082P01LogH4 q11EdgeS003G010082P01LogH3 q11EdgeS003G010082P01LogH4_exact hBridge32
theorem q11EdgeS003G010082P01LogH2_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 2 4 = q11EdgeS003G010082P01LogH2 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH2 = N3.frac (11790360981015763927989180056921543183826008553755728964447095153508896947616) (58948695081878905778781747024385778579591237798002441415873153328766385617455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH3 = N3.frac (342353495243615749744336434893270752008963052121177) (2396336810997734363052922868258382739502850284115939) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2396336810997734363052922868258382739502850284115939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11789739016375781155756349404877155715918247559600488283174630665753277123491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (342353495243615749744336434893270752008963052121177 : Int) * (11789739016375781155756349404877155715918247559600488283174630665753277123491 : Int) = (124392927996554446566130408877493581552198831048136254492897551123964825 : Int) * 4919900642625869950978369 * 2396336810997734363052922868258382739502850284115939 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH3) = N3.frac (124392927996554446566130408877493581552198831048136254492897551123964825) (11789739016375781155756349404877155715918247559600488283174630665753277123491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11789739016375781155756349404877155715918247559600488283174630665753277123491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58948695081878905778781747024385778579591237798002441415873153328766385617455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11789739016375781155756349404877155715918247559600488283174630665753277123491 + (124392927996554446566130408877493581552198831048136254492897551123964825 : Int) * 5) * (58948695081878905778781747024385778579591237798002441415873153328766385617455 : Int) = (11790360981015763927989180056921543183826008553755728964447095153508896947616 : Int) * 5 * 11789739016375781155756349404877155715918247559600488283174630665753277123491 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH3)) = N3.frac (11790360981015763927989180056921543183826008553755728964447095153508896947616) (58948695081878905778781747024385778579591237798002441415873153328766385617455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58948695081878905778781747024385778579591237798002441415873153328766385617455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58948695081878905778781747024385778579591237798002441415873153328766385617455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11790360981015763927989180056921543183826008553755728964447095153508896947616 : Int) * 58948695081878905778781747024385778579591237798002441415873153328766385617455 = (11790360981015763927989180056921543183826008553755728964447095153508896947616 : Int) * 58948695081878905778781747024385778579591237798002441415873153328766385617455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH3)) = q11EdgeS003G010082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 2 3 q11EdgeS003G010082P01LogH3 q11EdgeS003G010082P01LogH2 q11EdgeS003G010082P01LogH3_exact hBridge32
theorem q11EdgeS003G010082P01LogH1_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 1 5 = q11EdgeS003G010082P01LogH1 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH1 = N3.frac (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113) (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH2 = N3.frac (11790360981015763927989180056921543183826008553755728964447095153508896947616) (58948695081878905778781747024385778579591237798002441415873153328766385617455) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58948695081878905778781747024385778579591237798002441415873153328766385617455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (11790360981015763927989180056921543183826008553755728964447095153508896947616 : Int) * (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) = (856797167221110185562839121249844809409323654145207508407572860286362266669265458714025241362720 : Int) * 4919900642625869950978369 * 58948695081878905778781747024385778579591237798002441415873153328766385617455 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH2) = N3.frac (856797167221110185562839121249844809409323654145207508407572860286362266669265458714025241362720) (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 + (856797167221110185562839121249844809409323654145207508407572860286362266669265458714025241362720 : Int) * 3) * (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) = (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113 : Int) * 3 * 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH2)) = N3.frac (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113) (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113 : Int) * 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 = (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113 : Int) * 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH2)) = q11EdgeS003G010082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 1 4 q11EdgeS003G010082P01LogH2 q11EdgeS003G010082P01LogH1 q11EdgeS003G010082P01LogH2_exact hBridge32
theorem q11EdgeS003G010082P01LogH0_exact : hsum (q11EdgeS003G010082P01LogY ^ 2) 0 6 = q11EdgeS003G010082P01LogH0 := by
  have hBridge1 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt2 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge6 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge8 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G010082P01LogH0 = N3.frac (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476) (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G010082P01LogH1 = N3.frac (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113) (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179) := rfl
  have hInt19 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (363346452496527100225 : Int) * (19335638318186720310746909484957303706699187591306678985090521832512718892477347491011988685735618113 : Int) * (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) = (7025535589669060323554875147322657543761996710005699374210409741813977469084607138342658894638041844224300358645876375425 : Int) * 4919900642625869950978369 * 58004344563058497601684039937508161585669334802957601332746342778957297590632034676659823981482766179 := rfl
  have hBridge23 : ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH1) = N3.frac (7025535589669060323554875147322657543761996710005699374210409741813977469084607138342658894638041844224300358645876375425) (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 + (7025535589669060323554875147322657543761996710005699374210409741813977469084607138342658894638041844224300358645876375425 : Int) * 1) * (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) = (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476 : Int) * 1 * 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH1)) = N3.frac (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476) (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476 : Int) * 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 = (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476 : Int) * 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G010082P01LogY ^ 2) * q11EdgeS003G010082P01LogH1)) = q11EdgeS003G010082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 0 5 q11EdgeS003G010082P01LogH1 q11EdgeS003G010082P01LogH0 q11EdgeS003G010082P01LogH1_exact hBridge32
theorem q11EdgeS003G010082P01LogP0_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P01LogP0 := by
  have hBridge1 : q11EdgeS003G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G010082P01LogP1_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P01LogP1 := by
  have hBridge1 : q11EdgeS003G010082P01LogP1 = N3.frac (363346452496527100225) (4919900642625869950978369) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (363346452496527100225 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 1 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP0 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (363346452496527100225 : Int) * 4919900642625869950978369 = (363346452496527100225 : Int) * 4919900642625869950978369 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP0 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 0 q11EdgeS003G010082P01LogP0 q11EdgeS003G010082P01LogP1 q11EdgeS003G010082P01LogP0_exact hBridge19
theorem q11EdgeS003G010082P01LogP2_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P01LogP2 := by
  have hBridge1 : q11EdgeS003G010082P01LogP2 = N3.frac (132020644541811024623743464657847195050625) (24205422333310448111645685537963462015180305900161) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP1 = N3.frac (363346452496527100225) (4919900642625869950978369) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24205422333310448111645685537963462015180305900161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (363346452496527100225 : Int) * (363346452496527100225 : Int) * (24205422333310448111645685537963462015180305900161 : Int) = (132020644541811024623743464657847195050625 : Int) * 4919900642625869950978369 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP1 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (132020644541811024623743464657847195050625) (24205422333310448111645685537963462015180305900161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24205422333310448111645685537963462015180305900161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24205422333310448111645685537963462015180305900161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (132020644541811024623743464657847195050625 : Int) * 24205422333310448111645685537963462015180305900161 = (132020644541811024623743464657847195050625 : Int) * 24205422333310448111645685537963462015180305900161 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP1 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 1 q11EdgeS003G010082P01LogP1 q11EdgeS003G010082P01LogP2 q11EdgeS003G010082P01LogP1_exact hBridge19
theorem q11EdgeS003G010082P01LogP3_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P01LogP3 := by
  have hBridge1 : q11EdgeS003G010082P01LogP3 = N3.frac (47969232850572029255702724667979586470652193682136803323890625) (119088272892684658138953024291688441574931793531318063466410410765184617409) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP2 = N3.frac (132020644541811024623743464657847195050625) (24205422333310448111645685537963462015180305900161) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (24205422333310448111645685537963462015180305900161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (119088272892684658138953024291688441574931793531318063466410410765184617409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132020644541811024623743464657847195050625 : Int) * (363346452496527100225 : Int) * (119088272892684658138953024291688441574931793531318063466410410765184617409 : Int) = (47969232850572029255702724667979586470652193682136803323890625 : Int) * 24205422333310448111645685537963462015180305900161 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP2 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (47969232850572029255702724667979586470652193682136803323890625) (119088272892684658138953024291688441574931793531318063466410410765184617409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (119088272892684658138953024291688441574931793531318063466410410765184617409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119088272892684658138953024291688441574931793531318063466410410765184617409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47969232850572029255702724667979586470652193682136803323890625 : Int) * 119088272892684658138953024291688441574931793531318063466410410765184617409 = (47969232850572029255702724667979586470652193682136803323890625 : Int) * 119088272892684658138953024291688441574931793531318063466410410765184617409 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP2 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 2 q11EdgeS003G010082P01LogP2 q11EdgeS003G010082P01LogP3 q11EdgeS003G010082P01LogP2_exact hBridge19
theorem q11EdgeS003G010082P01LogP4_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P01LogP4 := by
  have hBridge1 : q11EdgeS003G010082P01LogP4 = N3.frac (17429450585235217087812126193671199676562156680188799059883917765975053496312890625) (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP3 = N3.frac (47969232850572029255702724667979586470652193682136803323890625) (119088272892684658138953024291688441574931793531318063466410410765184617409) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (119088272892684658138953024291688441574931793531318063466410410765184617409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47969232850572029255702724667979586470652193682136803323890625 : Int) * (363346452496527100225 : Int) * (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 : Int) = (17429450585235217087812126193671199676562156680188799059883917765975053496312890625 : Int) * 119088272892684658138953024291688441574931793531318063466410410765184617409 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP3 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (17429450585235217087812126193671199676562156680188799059883917765975053496312890625) (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17429450585235217087812126193671199676562156680188799059883917765975053496312890625 : Int) * 585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 = (17429450585235217087812126193671199676562156680188799059883917765975053496312890625 : Int) * 585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP3 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 3 q11EdgeS003G010082P01LogP3 q11EdgeS003G010082P01LogP4 q11EdgeS003G010082P01LogP3_exact hBridge19
theorem q11EdgeS003G010082P01LogP5_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P01LogP5 := by
  have hBridge1 : q11EdgeS003G010082P01LogP5 = N3.frac (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625) (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP4 = N3.frac (17429450585235217087812126193671199676562156680188799059883917765975053496312890625) (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17429450585235217087812126193671199676562156680188799059883917765975053496312890625 : Int) * (363346452496527100225 : Int) * (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 : Int) = (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625 : Int) * 585902470333924218198828686237456177633023583868258599320670129080376743339717521986462868499825921 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP4 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625) (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625 : Int) * 2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 = (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625 : Int) * 2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP4 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 4 q11EdgeS003G010082P01LogP4 q11EdgeS003G010082P01LogP5 q11EdgeS003G010082P01LogP4_exact hBridge19
theorem q11EdgeS003G010082P01LogP6_exact : (q11EdgeS003G010082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P01LogP6 := by
  have hBridge1 : q11EdgeS003G010082P01LogP6 = N3.frac (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625) (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281) := rfl
  have hBridge2 : q11EdgeS003G010082P01LogP5 = N3.frac (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625) (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849) := rfl
  have hBridge3 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hInt4 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge8 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge10 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge9.trans hBridge8
  have hInt11 : (2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6332929039108734271908080035206419465597734709715064381936014154856169821847437372671299811318837890625 : Int) * (363346452496527100225 : Int) * (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 : Int) = (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625 : Int) * 2882581940311958465881763784813698316132550979622411678058877198802270554371739112373278734545782634069357596376280136502849 * 4919900642625869950978369 := rfl
  have hBridge15 : (q11EdgeS003G010082P01LogP5 * (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625) (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625 : Int) * 14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 = (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625 : Int) * 14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 := rfl
  have hBridge19 : (q11EdgeS003G010082P01LogP5 * (q11EdgeS003G010082P01LogY ^ 2)) = q11EdgeS003G010082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01LogY ^ 2) 5 q11EdgeS003G010082P01LogP5 q11EdgeS003G010082P01LogP6 q11EdgeS003G010082P01LogP5_exact hBridge19
def q11EdgeS003G010082P01LogPositive : QI := ⟨((771572536329 : Rat) / 549755813888), ((385786268165 : Rat) / 274877906944)⟩
theorem q11EdgeS003G010082P01LogPositive_exact : logPos q11EdgeS003G010082P01LogArgument q11EdgeS003G010082P01LogK = q11EdgeS003G010082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G010082P01LogArgument q11EdgeS003G010082P01LogK q11EdgeS003G010082P01LogDown q11EdgeS003G010082P01LogUp q11EdgeS003G010082P01LogY q11EdgeS003G010082P01LogH0 q11EdgeS003G010082P01LogP6 q11EdgeS003G010082P01LogPositive
    q11EdgeS003G010082P01LogDown_exact q11EdgeS003G010082P01LogUp_exact q11EdgeS003G010082P01LogY_exact q11EdgeS003G010082P01LogH0_exact q11EdgeS003G010082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01LogDown = N3.frac (1118573276511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G010082P01LogUp = N3.frac (34955414891) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G010082P01LogY = N3.frac (19061648735) (2218084904287) := rfl
  have hBridge7 : q11EdgeS003G010082P01LogH0 = N3.frac (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476) (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051) := rfl
  have hBridge8 : q11EdgeS003G010082P01LogP6 = N3.frac (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625) (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1118573276511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118573276510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G010082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2218084904287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2218084904286 rfl
  have hInt15 : (0 : Int) * 2218084904287 ≤ (19061648735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19061648735 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G010082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19061648735 : Int) * (285382637626473557182618169571703455954666308979328761827203053091166598860271256732092937378927118814710626341610379390157476 : Int) * (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) = (5439863593503633083781003796004476672993393265902941234032621365543373638839142042644159573691460330011623509995615166165265323846192860 : Int) * 2218084904287 * 285375612090883888122294614696556133297122546982618756127828842681424784882802172124954594720032480772866402041251733513782051 := rfl
  have hBridge21 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0) = N3.frac (5439863593503633083781003796004476672993393265902941234032621365543373638839142042644159573691460330011623509995615166165265323846192860) (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5439863593503633083781003796004476672993393265902941234032621365543373638839142042644159573691460330011623509995615166165265323846192860 : Int) * (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) = (10879727187007266167562007592008953345986786531805882468065242731086747277678284085288319147382920660023247019991230332330530647692385720 : Int) * 1 * 632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) = N3.frac (10879727187007266167562007592008953345986786531805882468065242731086747277678284085288319147382920660023247019991230332330530647692385720) (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31456917244587274513031950014307237890374582395434852769537561776845829235744118994711260611493686322819554211793076125162721059165597473923546720112384635655647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19061648735 : Int) * (2301047300272398731627959597424883258076932332570455935871676687750638854883026558244381479670742345717490023248886962890625 : Int) * (31456917244587274513031950014307237890374582395434852769537561776845829235744118994711260611493686322819554211793076125162721059165597473923546720112384635655647 : Int) = (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 2218084904287 * 14182016740562531554243201980801830894154291998559389215315184829394777392032517923487895469420975926310048103073917462440160382357154099357705873281 := rfl
  have hBridge31 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) = N3.frac (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375) (31456917244587274513031950014307237890374582395434852769537561776845829235744118994711260611493686322819554211793076125162721059165597473923546720112384635655647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2218084904287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (19061648735 : Int) * (19061648735 : Int) * (4919900642625869950978369 : Int) = (363346452496527100225 : Int) * 2218084904287 * 2218084904287 := rfl
  have hBridge36 : (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) = N3.frac (363346452496527100225) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G010082P01LogY ^ 2) = (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogY) := pow_two q11EdgeS003G010082P01LogY
  have hBridge38 : (q11EdgeS003G010082P01LogY ^ 2) = N3.frac (363346452496527100225) (4919900642625869950978369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4919900642625869950978369 - (363346452496527100225 : Int) * 1) * (4919900642625869950978369 : Int) = (4919537296173373423878144 : Int) * 1 * 4919900642625869950978369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2)) = N3.frac (4919537296173373423878144) (4919900642625869950978369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (31456917244587274513031950014307237890374582395434852769537561776845829235744118994711260611493686322819554211793076125162721059165597473923546720112384635655647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4919900642625869950978369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31454594075865477465650417282720576651017863125748539913096750501176329630133743431826056807825780255324929289898867089470649987552518932826771345463164610281472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4919537296173373423878144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 4919900642625869950978369 * (31454594075865477465650417282720576651017863125748539913096750501176329630133743431826056807825780255324929289898867089470649987552518932826771345463164610281472 : Int) = (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 31456917244587274513031950014307237890374582395434852769537561776845829235744118994711260611493686322819554211793076125162721059165597473923546720112384635655647 * (4919537296173373423878144 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))) = N3.frac (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375) (31454594075865477465650417282720576651017863125748539913096750501176329630133743431826056807825780255324929289898867089470649987552518932826771345463164610281472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (31454594075865477465650417282720576651017863125748539913096750501176329630133743431826056807825780255324929289898867089470649987552518932826771345463164610281472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * (15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 : Int) = (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 1 * 31454594075865477465650417282720576651017863125748539913096750501176329630133743431826056807825780255324929289898867089470649987552518932826771345463164610281472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2)))) = N3.frac (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375) (15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G010082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G010082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G010082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G010082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((34955414891 : Int) * 1099511627776 - (1118573276511 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1118573276511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1118573276511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1118573276511 : Int) = (1 : Int) * 1099511627776 * (1118573276511 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) / q11EdgeS003G010082P01LogDown) = N3.frac (1) (1118573276511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10879727187007266167562007592008953345986786531805882468065242731086747277678284085288319147382920660023247019991230332330530647692385720 : Int) * 15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 - (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637) * (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) = (8920537278112278014598641844857543625375053465915160463238403853801163585452362157603224966889077239225062377595002971555343555797109575021648475444875825507905 : Int) * 632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 * 15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) = N3.frac (8920537278112278014598641844857543625375053465915160463238403853801163585452362157603224966889077239225062377595002971555343555797109575021648475444875825507905) (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G010082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8920537278112278014598641844857543625375053465915160463238403853801163585452362157603224966889077239225062377595002971555343555797109575021648475444875825507905 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) * (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Int) = (347332202366092131546863956080908611514325381651980863435440253697373704676953746391377776977194800593651781382355966575947470725337244163422282048312209178991806596592789140021 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogK : Rat) * L2.lo)) = N3.frac (347332202366092131546863956080908611514325381651980863435440253697373704676953746391377776977194800593651781382355966575947470725337244163422282048312209178991806596592789140021) (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10879727187007266167562007592008953345986786531805882468065242731086747277678284085288319147382920660023247019991230332330530647692385720 : Int) * 15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 + (43861755360412534438151700550885135213844835729822230688381587057390955123622891766930418052823234050756726369037266766342073974609375 : Int) * 632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637) * (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) = (8920537278112278014598644739733397412602326383927396821657327967560321753719587590787970754692115398335918995002594457888790905741049931481255054021758149726655 : Int) * 632987337230452228930970266590026254472870878356451584338406233256146074409559820470135611633804120676614541158307912756590090787713552637 * 15727297037932738732825208641360288325508931562874269956548375250588164815066871715913028403912890127662464644949433544735324993776259466413385672731582305140736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) = N3.frac (8920537278112278014598644739733397412602326383927396821657327967560321753719587590787970754692115398335918995002594457888790905741049931481255054021758149726655) (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1118573276511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8920537278112278014598644739733397412602326383927396821657327967560321753719587590787970754692115398335918995002594457888790905741049931481255054021758149726655 : Int) * 1118573276511 + (1 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) * (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) = (8920537278576262639611878324979063091373964007862091928519707280258491877426927534141629112225958819631218549370781652986045893514929508810048754235840634556863 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 * 1118573276511 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) / q11EdgeS003G010082P01LogDown)) = N3.frac (8920537278576262639611878324979063091373964007862091928519707280258491877426927534141629112225958819631218549370781652986045893514929508810048754235840634556863) (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G010082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8920537278576262639611878324979063091373964007862091928519707280258491877426927534141629112225958819631218549370781652986045893514929508810048754235840634556863 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288) * (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Int) = (347332202366313376657400168088729255999019564196821061234533925929814190683264570853828387625889456543080538118364624713200481000359980973982952771454927462565072365788481408459 : Int) * 519000802251780378183231885164889514741794741574850908566096383269409438897206766625129937329125374212861333283331306976265724794616562391641727200142216069644288 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) / q11EdgeS003G010082P01LogDown)) + ((q11EdgeS003G010082P01LogK : Rat) * L2.hi)) = N3.frac (347332202366313376657400168088729255999019564196821061234533925929814190683264570853828387625889456543080538118364624713200481000359980973982952771454927462565072365788481408459) (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1543145072658 : Int) * 247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 ≤ (347332202366092131546863956080908611514325381651980863435440253697373704676953746391377776977194800593651781382355966575947470725337244163422282048312209178991806596592789140021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126681068561793288976502262458166590671635498412891962749118369330239882102569446545065506913680546773058581278866921396999114110365601458298757439617073234712162768424896823296 rfl
  have hInt114 : (347332202366092131546863956080908611514325381651980863435440253697373704676953746391377776977194800593651781382355966575947470725337244163422282048312209178991806596592789140021 : Int) * 1099511627776 < ((1543145072658 : Int)+1) * 247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120797799089087704953948122237310663595959192660931445647648476024512390931148074466825828253787225812267295569035046117165679283063469201167855948512264109287837231575103176703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogK : Rat) * L2.lo))) = N3.frac (1543145072658) 1099511627776 := root129_rdn_cert (1543145072658 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1543145072660 : Int)-1) * 247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 < (347332202366313376657400168088729255999019564196821061234533925929814190683264570853828387625889456543080538118364624713200481000359980973982952771454927462565072365788481408459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122463772534063807957965937386186703838972799218364728144402125818851622386523029884634624294907830340537126151530306529137106706934144807829358384525943535328487125868225757183 rfl
  have hInt118 : (347332202366313376657400168088729255999019564196821061234533925929814190683264570853828387625889456543080538118364624713200481000359980973982952771454927462565072365788481408459 : Int) * 1099511627776 ≤ (1543145072660 : Int) * 247478867650880993930450384695477254267594691073823408396766845354752273033717521011891335167467772585325876847901967514164793393429070659466613388129337344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125015095116817185972484447309290550428621891855458680252364719535900650647194491127256710872559942244788750696371660985027686686494925851637255003603393808671512874131774242816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) / q11EdgeS003G010082P01LogDown)) + ((q11EdgeS003G010082P01LogK : Rat) * L2.hi))) = N3.frac (1543145072660) 1099511627776 := root129_rup_cert (1543145072660 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G010082P01LogPositive.lo = N3.frac (771572536329) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G010082P01LogPositive.hi = N3.frac (385786268165) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1543145072658 : Int) * 549755813888 = (771572536329 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogK : Rat) * L2.lo))) = q11EdgeS003G010082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1543145072660 : Int) * 274877906944 = (385786268165 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G010082P01LogY * q11EdgeS003G010082P01LogP6) / ((1 : Rat) - (q11EdgeS003G010082P01LogY ^ 2))))) + ((q11EdgeS003G010082P01LogUp - q11EdgeS003G010082P01LogDown) / q11EdgeS003G010082P01LogDown)) + ((q11EdgeS003G010082P01LogK : Rat) * L2.hi))) = q11EdgeS003G010082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G010082P01LogValue : QI := ⟨((771572536329 : Rat) / 549755813888), ((385786268165 : Rat) / 274877906944)⟩
theorem q11EdgeS003G010082P01LogValue_exact : logI q11EdgeS003G010082P01LogArgument = q11EdgeS003G010082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G010082P01LogArgument q11EdgeS003G010082P01LogK q11EdgeS003G010082P01LogPositive q11EdgeS003G010082P01LogValue q11EdgeS003G010082P01LogK_exact q11EdgeS003G010082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01LogArgument = N3.frac (101604692265759958307822647264367490103889) (24968310733120700221719554790310506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24968310733120700221719554790310506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24968310733120700221719554790310506249999 rfl
  have hInt7 : (0 : Int) * 24968310733120700221719554790310506250000 < (101604692265759958307822647264367490103889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101604692265759958307822647264367490103888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G010082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P01LogPositive.lo = N3.frac (771572536329) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G010082P01LogPositive.hi = N3.frac (385786268165) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G010082P01LogValue.lo = N3.frac (771572536329) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G010082P01LogValue.hi = N3.frac (385786268165) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (771572536329 : Int) * 549755813888 = (771572536329 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G010082P01LogPositive.lo = q11EdgeS003G010082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385786268165 : Int) * 274877906944 = (385786268165 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G010082P01LogPositive.hi = q11EdgeS003G010082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G010082P01AtanMagnitude : Rat := ((45211426537383444881 : Rat) / 5430659143750000000)
def q11EdgeS003G010082P01AtanReduced : Rat := ((5430659143750000000 : Rat) / 45211426537383444881)
def q11EdgeS003G010082P01AtanRatio : Rat := ((5430659143750000000 : Rat) / 45211426537383444881)
def q11EdgeS003G010082P01AtanDown : Rat := ((66034997481 : Rat) / 549755813888)
def q11EdgeS003G010082P01AtanUp : Rat := ((132069994963 : Rat) / 1099511627776)
def q11EdgeS003G010082P01AtanIndex : Nat := 0
theorem q11EdgeS003G010082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G010082P01AtanArgument = q11EdgeS003G010082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G010082P01AtanArgument = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5430659143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5430659143749999999 rfl
  have hInt5 : (0 : Int) * 5430659143750000000 ≤ (45211426537383444881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45211426537383444881 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G010082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G010082P01AtanMagnitude = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hInt8 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45211426537383444881 : Int) * 5430659143750000000 = (45211426537383444881 : Int) * 5430659143750000000 := rfl
  have hBridge11 : q11EdgeS003G010082P01AtanArgument = q11EdgeS003G010082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G010082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G010082P01AtanMagnitude = q11EdgeS003G010082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G010082P01AtanMagnitude = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5430659143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5430659143749999999 rfl
  have hInt5 : (1 : Int) * 5430659143750000000 < (45211426537383444881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39780767393633444880 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5430659143750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5430659143750000000 * (45211426537383444881 : Int) = (5430659143750000000 : Int) * 1 * (45211426537383444881 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G010082P01AtanMagnitude) = N3.frac (5430659143750000000) (45211426537383444881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G010082P01AtanReduced = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hInt14 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5430659143750000000 : Int) * 45211426537383444881 = (5430659143750000000 : Int) * 45211426537383444881 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G010082P01AtanMagnitude) = q11EdgeS003G010082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G010082P01AtanIndex_exact : atIdx q11EdgeS003G010082P01AtanReduced = q11EdgeS003G010082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G010082P01AtanReduced = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (45211426537383444881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45211426537383444880 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5430659143750000000 : Int) * 8 < (1 : Int) * 45211426537383444881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1766153387383444880 rfl
  have hBridge13 : q11EdgeS003G010082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G010082P01AtanIndex]
theorem q11EdgeS003G010082P01AtanRatio_exact : (q11EdgeS003G010082P01AtanReduced - (q11EdgeS003G010082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G010082P01AtanReduced * ((q11EdgeS003G010082P01AtanIndex : Rat) / 4)) = q11EdgeS003G010082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G010082P01AtanReduced = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G010082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G010082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G010082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5430659143750000000 : Int) * 1 - (0 : Int) * 45211426537383444881) * (45211426537383444881 : Int) = (5430659143750000000 : Int) * 45211426537383444881 * 1 := rfl
  have hBridge16 : (q11EdgeS003G010082P01AtanReduced - ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (5430659143750000000) (45211426537383444881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5430659143750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 45211426537383444881 * 1 := rfl
  have hBridge22 : (q11EdgeS003G010082P01AtanReduced * ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G010082P01AtanReduced * ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5430659143750000000 : Int) * 1 * (45211426537383444881 : Int) = (5430659143750000000 : Int) * 45211426537383444881 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P01AtanReduced - ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P01AtanReduced * ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5430659143750000000) (45211426537383444881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G010082P01AtanRatio = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hInt35 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45211426537383444881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5430659143750000000 : Int) * 45211426537383444881 = (5430659143750000000 : Int) * 45211426537383444881 := rfl
  have hBridge38 : ((q11EdgeS003G010082P01AtanReduced - ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G010082P01AtanReduced * ((q11EdgeS003G010082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G010082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G010082P01AtanDown_exact : rdn q11EdgeS003G010082P01AtanRatio = q11EdgeS003G010082P01AtanDown := by
  have hBridge1 : q11EdgeS003G010082P01AtanRatio = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hInt2 : 0 < (45211426537383444881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132069994962 : Int) * 45211426537383444881 ≤ (5430659143750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24116206704125310478 rfl
  have hInt4 : (5430659143750000000 : Int) * 1099511627776 < ((132069994962 : Int)+1) * 45211426537383444881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21095219833258134402 rfl
  have hBridge5 : (rdn q11EdgeS003G010082P01AtanRatio) = N3.frac (132069994962) 1099511627776 := root129_rdn_cert (132069994962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132069994962 : Int) * 549755813888 = (66034997481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G010082P01AtanRatio) = q11EdgeS003G010082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G010082P01AtanUp_exact : rup q11EdgeS003G010082P01AtanRatio = q11EdgeS003G010082P01AtanUp := by
  have hBridge1 : q11EdgeS003G010082P01AtanRatio = N3.frac (5430659143750000000) (45211426537383444881) := rfl
  have hInt2 : 0 < (45211426537383444881 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132069994963 : Int)-1) * 45211426537383444881 < (5430659143750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24116206704125310477 rfl
  have hInt4 : (5430659143750000000 : Int) * 1099511627776 ≤ (132069994963 : Int) * 45211426537383444881 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21095219833258134403 rfl
  have hBridge5 : (rup q11EdgeS003G010082P01AtanRatio) = N3.frac (132069994963) 1099511627776 := root129_rup_cert (132069994963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G010082P01AtanUp = N3.frac (132069994963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132069994963 : Int) * 1099511627776 = (132069994963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G010082P01AtanRatio) = q11EdgeS003G010082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G010082P01AtanH0 : Rat := ((966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G010082P01AtanH1 : Rat := ((3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G010082P01AtanH2 : Rat := ((2104073438739742917507533237113956549885619587657463986671244186581646413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G010082P01AtanH3 : Rat := ((993639970396325196071410631775956099521765359591 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G010082P01AtanH4 : Rat := ((3285300415909389143333735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G010082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G010082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G010082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G010082P01AtanP1 : Rat := ((4360620892315676345361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G010082P01AtanP2 : Rat := ((19015014566499965397482419319044477346220321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G010082P01AtanP3 : Rat := ((82917269786366662734877810663139971234033551862811518819992280881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G010082P01AtanP4 : Rat := ((361570778964205866987498331559780829422438669673899807699615921195889600302744673343041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G010082P01AtanP5 : Rat := ((1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G010082P01AtanP6 : Rat := ((6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G010082P01AtanH6_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 6 0 = q11EdgeS003G010082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G010082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G010082P01AtanH5_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 5 1 = q11EdgeS003G010082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4360620892315676345361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH6)) = q11EdgeS003G010082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 5 0 q11EdgeS003G010082P01AtanH6 q11EdgeS003G010082P01AtanH5 q11EdgeS003G010082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b6971d937d15c69 : q11EdgeS003G010082P01AtanH4 = N3.frac (3285300415909389143333735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanH4_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 4 2 = q11EdgeS003G010082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH4 = N3.frac (3285300415909389143333735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b6971d937d15c69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4360620892315676345361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4360620892315676345361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH5) = N3.frac (-4360620892315676345361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4360620892315676345361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3285300415909389143333735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH5)) = N3.frac (3285300415909389143333735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3285300415909389143333735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3285300415909389143333735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH5)) = q11EdgeS003G010082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 4 1 q11EdgeS003G010082P01AtanH5 q11EdgeS003G010082P01AtanH4 q11EdgeS003G010082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea5f1412658e173d : q11EdgeS003G010082P01AtanH3 = N3.frac (993639970396325196071410631775956099521765359591) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanH3_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 3 3 = q11EdgeS003G010082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH3 = N3.frac (993639970396325196071410631775956099521765359591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea5f1412658e173d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH4 = N3.frac (3285300415909389143333735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b6971d937d15c69
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4360620892315676345361 : Int) * (3285300415909389143333735 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1591772181238651456231812959498353784526894815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH4) = N3.frac (-1591772181238651456231812959498353784526894815) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1591772181238651456231812959498353784526894815 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993639970396325196071410631775956099521765359591 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH4)) = N3.frac (993639970396325196071410631775956099521765359591) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993639970396325196071410631775956099521765359591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993639970396325196071410631775956099521765359591 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH4)) = q11EdgeS003G010082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 3 2 q11EdgeS003G010082P01AtanH4 q11EdgeS003G010082P01AtanH3 q11EdgeS003G010082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acf776a84ea45275 : q11EdgeS003G010082P01AtanH2 = N3.frac (2104073438739742917507533237113956549885619587657463986671244186581646413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanH2_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 2 4 = q11EdgeS003G010082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH2 = N3.frac (2104073438739742917507533237113956549885619587657463986671244186581646413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acf776a84ea45275
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH3 = N3.frac (993639970396325196071410631775956099521765359591) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ea5f1412658e173d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4360620892315676345361 : Int) * (993639970396325196071410631775956099521765359591 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-4332887214350145804474313693473457893864395154203014463762654869707351 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH3) = N3.frac (-4332887214350145804474313693473457893864395154203014463762654869707351) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-4332887214350145804474313693473457893864395154203014463762654869707351 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2104073438739742917507533237113956549885619587657463986671244186581646413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH3)) = N3.frac (2104073438739742917507533237113956549885619587657463986671244186581646413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2104073438739742917507533237113956549885619587657463986671244186581646413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2104073438739742917507533237113956549885619587657463986671244186581646413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH3)) = q11EdgeS003G010082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 2 3 q11EdgeS003G010082P01AtanH3 q11EdgeS003G010082P01AtanH2 q11EdgeS003G010082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e7dcc4df7388802 : q11EdgeS003G010082P01AtanH1 = N3.frac (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanH1_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 1 5 = q11EdgeS003G010082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH1 = N3.frac (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e7dcc4df7388802
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH2 = N3.frac (2104073438739742917507533237113956549885619587657463986671244186581646413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_acf776a84ea45275
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4360620892315676345361 : Int) * (2104073438739742917507533237113956549885619587657463986671244186581646413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-9175066595935011330304895962966970511689844635058403674017060950067324992895571731094174840093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH2) = N3.frac (-9175066595935011330304895962966970511689844635058403674017060950067324992895571731094174840093) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-9175066595935011330304895962966970511689844635058403674017060950067324992895571731094174840093 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH2)) = N3.frac (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH2)) = q11EdgeS003G010082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 1 4 q11EdgeS003G010082P01AtanH2 q11EdgeS003G010082P01AtanH1 q11EdgeS003G010082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b8bdcd41c257f50 : q11EdgeS003G010082P01AtanH0 = N3.frac (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanH0_exact : hsum (-q11EdgeS003G010082P01AtanDown ^ 2) 0 6 = q11EdgeS003G010082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge8 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (-4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G010082P01AtanH0 = N3.frac (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5b8bdcd41c257f50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G010082P01AtanH1 = N3.frac (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8e7dcc4df7388802
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4360620892315676345361 : Int) * (3184799053452626144610973424905152073316654064170259618781116860163683159496104736989687801536681 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-4629233763437570674786373679792276941737489742774025339931622962282193124260537765594756607208861876957638045955228947 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH1) = N3.frac (-4629233763437570674786373679792276941737489742774025339931622962282193124260537765594756607208861876957638045955228947) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-4629233763437570674786373679792276941737489742774025339931622962282193124260537765594756607208861876957638045955228947 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH1)) = N3.frac (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G010082P01AtanDown ^ 2)) * q11EdgeS003G010082P01AtanH1)) = q11EdgeS003G010082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G010082P01AtanDown ^ 2) 0 5 q11EdgeS003G010082P01AtanH1 q11EdgeS003G010082P01AtanH0 q11EdgeS003G010082P01AtanH1_exact hBridge33
theorem q11EdgeS003G010082P01AtanP0_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G010082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G010082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_981ee2a1a3c47d43 : q11EdgeS003G010082P01AtanP1 = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP1_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G010082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP1 = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_981ee2a1a3c47d43
  have hBridge2 : q11EdgeS003G010082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP0 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4360620892315676345361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4360620892315676345361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP0 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 0 q11EdgeS003G010082P01AtanP0 q11EdgeS003G010082P01AtanP1 q11EdgeS003G010082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4fc2e0a7b8ac74fb : q11EdgeS003G010082P01AtanP2 = N3.frac (19015014566499965397482419319044477346220321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP2_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G010082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP2 = N3.frac (19015014566499965397482419319044477346220321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fc2e0a7b8ac74fb
  have hBridge2 : q11EdgeS003G010082P01AtanP1 = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_981ee2a1a3c47d43
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4360620892315676345361 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19015014566499965397482419319044477346220321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP1 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (19015014566499965397482419319044477346220321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19015014566499965397482419319044477346220321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19015014566499965397482419319044477346220321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP1 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 1 q11EdgeS003G010082P01AtanP1 q11EdgeS003G010082P01AtanP2 q11EdgeS003G010082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_69b54f51d2ce2403 : q11EdgeS003G010082P01AtanP3 = N3.frac (82917269786366662734877810663139971234033551862811518819992280881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP3_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G010082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP3 = N3.frac (82917269786366662734877810663139971234033551862811518819992280881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69b54f51d2ce2403
  have hBridge2 : q11EdgeS003G010082P01AtanP2 = N3.frac (19015014566499965397482419319044477346220321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4fc2e0a7b8ac74fb
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19015014566499965397482419319044477346220321 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (82917269786366662734877810663139971234033551862811518819992280881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP2 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (82917269786366662734877810663139971234033551862811518819992280881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82917269786366662734877810663139971234033551862811518819992280881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (82917269786366662734877810663139971234033551862811518819992280881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP2 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 2 q11EdgeS003G010082P01AtanP2 q11EdgeS003G010082P01AtanP3 q11EdgeS003G010082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5b77327626171a8 : q11EdgeS003G010082P01AtanP4 = N3.frac (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP4_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G010082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP4 = N3.frac (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b77327626171a8
  have hBridge2 : q11EdgeS003G010082P01AtanP3 = N3.frac (82917269786366662734877810663139971234033551862811518819992280881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_69b54f51d2ce2403
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82917269786366662734877810663139971234033551862811518819992280881 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP3 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP3 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 3 q11EdgeS003G010082P01AtanP3 q11EdgeS003G010082P01AtanP4 q11EdgeS003G010082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_459be798ac8c3345 : q11EdgeS003G010082P01AtanP5 = N3.frac (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP5_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G010082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP5 = N3.frac (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_459be798ac8c3345
  have hBridge2 : q11EdgeS003G010082P01AtanP4 = N3.frac (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b77327626171a8
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361570778964205866987498331559780829422438669673899807699615921195889600302744673343041 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP4 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP4 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 4 q11EdgeS003G010082P01AtanP4 q11EdgeS003G010082P01AtanP5 q11EdgeS003G010082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8f859a502a224c7 : q11EdgeS003G010082P01AtanP6 = N3.frac (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanP6_exact : (q11EdgeS003G010082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G010082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G010082P01AtanP6 = N3.frac (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8f859a502a224c7
  have hBridge2 : q11EdgeS003G010082P01AtanP5 = N3.frac (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_459be798ac8c3345
  have hBridge3 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66034997481 : Int) * (66034997481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4360620892315676345361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G010082P01AtanDown ^ 2) = (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanDown) := pow_two q11EdgeS003G010082P01AtanDown
  have hBridge10 : (q11EdgeS003G010082P01AtanDown ^ 2) = N3.frac (4360620892315676345361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1576673092802169565867408772538971183703451015494919108220547039285717258092165753120177545071012941141982801 : Int) * (4360620892315676345361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G010082P01AtanP5 * (q11EdgeS003G010082P01AtanDown ^ 2)) = N3.frac (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G010082P01AtanP5 * (q11EdgeS003G010082P01AtanDown ^ 2)) = q11EdgeS003G010082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G010082P01AtanDown ^ 2) 5 q11EdgeS003G010082P01AtanP5 q11EdgeS003G010082P01AtanP6 q11EdgeS003G010082P01AtanP5_exact hBridge19
def q11EdgeS003G010082P01AtanSeries : QI := ⟨((250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Rat) / (5005 * 2 ^ 507)), ((250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G010082P01AtanShifted : QI := ⟨((250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Rat) / (5005 * 2 ^ 507)), ((250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G010082P01AtanPositive : QI := ⟨((58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G010082P01AtanValue : QI := ⟨((199458570125 : Rat) / 137438953472), ((797834280501 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7aea63a8c1b8f4ec : q11EdgeS003G010082P01AtanSeries.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba09150e68745b0b : q11EdgeS003G010082P01AtanSeries.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanSeries_exact : atser q11EdgeS003G010082P01AtanRatio = q11EdgeS003G010082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G010082P01AtanRatio q11EdgeS003G010082P01AtanDown q11EdgeS003G010082P01AtanUp q11EdgeS003G010082P01AtanH0 q11EdgeS003G010082P01AtanP6 q11EdgeS003G010082P01AtanSeries
    q11EdgeS003G010082P01AtanDown_exact q11EdgeS003G010082P01AtanUp_exact q11EdgeS003G010082P01AtanH0_exact q11EdgeS003G010082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01AtanDown = N3.frac (66034997481) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G010082P01AtanUp = N3.frac (132069994963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G010082P01AtanH0 = N3.frac (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5b8bdcd41c257f50
  have hBridge7 : q11EdgeS003G010082P01AtanP6 = N3.frac (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f8f859a502a224c7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (66034997481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66034997481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G010082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (66034997481 : Int) * (966236198915722397115769174387746367215427285881494580558314326518332391325430731699652763913155459512517675635204717293 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (63805404961450743424835099096072281076337641807523161491683438125244290961495524619026557113579908471670502198538718581362572138933 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) = N3.frac (63805404961450743424835099096072281076337641807523161491683438125244290961495524619026557113579908471670502198538718581362572138933) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66034997481 : Int) * (6875273628825113831612806478562357197057411790884157560931446609925430974171558160502860878036352484801570764823315420424798136161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) = N3.frac (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat)) = N3.frac (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((63805404961450743424835099096072281076337641807523161491683438125244290961495524619026557113579908471670502198538718581362572138933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) - ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat))) = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((63805404961450743424835099096072281076337641807523161491683438125244290961495524619026557113579908471670502198538718581362572138933 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (454008676760652120860089933979205738009108408223415043298915180900111823977258219190651411774423984560299816239950877197820000871325130010441 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (250692004838986585493454579951780243150974532952789204827070991087991909663510100174217671598334786621960588082040316549717376279510151670333531190960757961 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) + ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat))) = N3.frac (250692004838986585493454579951780243150974532952789204827070991087991909663510100174217671598334786621960588082040316549717376279510151670333531190960757961) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((132069994963 : Int) * 549755813888 - (66034997481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G010082P01AtanUp - q11EdgeS003G010082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((250692004838986585493454579951780243150974532952789204827070991087991909663510100174217671598334786621960588082040316549717376279510151670333531190960757961 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) + ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P01AtanUp - q11EdgeS003G010082P01AtanDown)) = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G010082P01AtanSeries.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7aea63a8c1b8f4ec
  have hBridge52 : q11EdgeS003G010082P01AtanSeries.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba09150e68745b0b
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) - ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat))) = q11EdgeS003G010082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanH0) + ((q11EdgeS003G010082P01AtanDown * q11EdgeS003G010082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G010082P01AtanUp - q11EdgeS003G010082P01AtanDown)) = q11EdgeS003G010082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e16fa0967ffba0c5 : q11EdgeS003G010082P01AtanShifted.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1496eda265604790 : q11EdgeS003G010082P01AtanShifted.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanShifted_exact : atanS q11EdgeS003G010082P01AtanReduced = q11EdgeS003G010082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G010082P01AtanReduced q11EdgeS003G010082P01AtanRatio q11EdgeS003G010082P01AtanIndex q11EdgeS003G010082P01AtanSeries q11EdgeS003G010082P01AtanShifted
    q11EdgeS003G010082P01AtanIndex_exact q11EdgeS003G010082P01AtanRatio_exact q11EdgeS003G010082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01AtanSeries.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7aea63a8c1b8f4ec
  have hBridge5 : q11EdgeS003G010082P01AtanSeries.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba09150e68745b0b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G010082P01AtanSeries.lo) = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G010082P01AtanSeries.hi) = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G010082P01AtanShifted.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e16fa0967ffba0c5
  have hBridge17 : q11EdgeS003G010082P01AtanShifted.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1496eda265604790
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G010082P01AtanSeries.lo) = q11EdgeS003G010082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G010082P01AtanSeries.hi) = q11EdgeS003G010082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G010082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db023b9c88722dfb : q11EdgeS003G010082P01AtanPositive.lo = N3.frac (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f455d735437046f : q11EdgeS003G010082P01AtanPositive.hi = N3.frac (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G010082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G010082P01AtanPositive_exact : atanP q11EdgeS003G010082P01AtanMagnitude = q11EdgeS003G010082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G010082P01AtanMagnitude q11EdgeS003G010082P01AtanReduced q11EdgeS003G010082P01AtanShifted q11EdgeS003G010082P01AtanPositive
    q11EdgeS003G010082P01AtanReduced_exact q11EdgeS003G010082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01AtanMagnitude = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5430659143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5430659143749999999 rfl
  have hInt7 : (1 : Int) * 5430659143750000000 < (45211426537383444881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39780767393633444880 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G010082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G010082P01AtanShifted.lo = N3.frac (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e16fa0967ffba0c5
  have hBridge24 : q11EdgeS003G010082P01AtanShifted.hi = N3.frac (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1496eda265604790
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (250692004840893854962977473154669024173327413489931750445239714306992163640917935324705089436311121100211659531705225459661546219401718701372940110389222601 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P01AtanShifted.hi) = N3.frac (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (250692004838636998812348877818717973901810544534522191352738961504651744974217014069755182769557985034894281613928885691212614104067830269662610840852718391 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P01AtanShifted.lo) = N3.frac (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G010082P01AtanPositive.lo = N3.frac (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db023b9c88722dfb
  have hBridge46 : q11EdgeS003G010082P01AtanPositive.hi = N3.frac (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f455d735437046f
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G010082P01AtanShifted.hi) = q11EdgeS003G010082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G010082P01AtanShifted.lo) = q11EdgeS003G010082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G010082P01AtanValue_exact : atanI q11EdgeS003G010082P01AtanArgument = q11EdgeS003G010082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G010082P01AtanArgument q11EdgeS003G010082P01AtanMagnitude q11EdgeS003G010082P01AtanPositive q11EdgeS003G010082P01AtanValue
    q11EdgeS003G010082P01AtanMagnitude_exact q11EdgeS003G010082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01AtanArgument = N3.frac (45211426537383444881) (5430659143750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5430659143750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5430659143749999999 rfl
  have hInt7 : (0 : Int) * 5430659143750000000 ≤ (45211426537383444881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45211426537383444881 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G010082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G010082P01AtanPositive.lo = N3.frac (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db023b9c88722dfb
  have hBridge10 : q11EdgeS003G010082P01AtanPositive.hi = N3.frac (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f455d735437046f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1595668561000 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13832332728458187609522701209236731661914521298582971191514452766795797485463698585446407141709482124435869365063905252947743535153280055542232079775411749133473697234944 rfl
  have hInt13 : (58047674748868712055839120197880403322240463427275509813285836006541825367796488226608000454646334584556243475790881965866384463445539715679457700812284946642262558952219 : Int) * 1099511627776 < ((1595668561000 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26166007097030557652723427776657149580381116983754771170213753525492165529686194352031050895622427803640761138008453524887052287630304886430202687277388250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G010082P01AtanPositive.lo) = N3.frac (1595668561000) 1099511627776 := root129_rdn_cert (1595668561000 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1595668561002 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21163697022893240656384432403764544451544747251381167773314742225322992111552191558509395822492099956231816147846450756971810480396591115846909617426183023354471207927807 rfl
  have hInt17 : (58047674748911758170972671225772782547199705641331290695108061588745224335546537820824069532012144780469929630681222312481883050899978666240352742959049402457166236693733 : Int) * 1099511627776 ≤ (1595668561002 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18834642802595504605861696582129336790750891030956574588413464066964970903597701378968062214839809971844814355225908020862985342386993826125525149626616976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G010082P01AtanPositive.hi) = N3.frac (1595668561002) 1099511627776 := root129_rup_cert (1595668561002 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G010082P01AtanValue.lo = N3.frac (199458570125) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G010082P01AtanValue.hi = N3.frac (797834280501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595668561000 : Int) * 137438953472 = (199458570125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G010082P01AtanPositive.lo) = q11EdgeS003G010082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595668561002 : Int) * 549755813888 = (797834280501 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G010082P01AtanPositive.hi) = q11EdgeS003G010082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G010082P01 : EV := ⟨⟨((-68233720675 : Rat) / 274877906944), ((-272934882697 : Rat) / 1099511627776)⟩, ⟨((771572536329 : Rat) / 1099511627776), ((385786268165 : Rat) / 549755813888)⟩, ⟨((199458570125 : Rat) / 137438953472), ((797834280501 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G010082P01AtU_exact : edge q11EdgeS003G010082P01U q11EdgeS003G010082Y = q11EdgeS003G010082P01 := by
  refine q11Edge082_exact q11EdgeS003G010082P01U q11EdgeS003G010082Y q11EdgeS003G010082P01LogArgument q11EdgeS003G010082P01AtanArgument q11EdgeS003G010082P01LogValue q11EdgeS003G010082P01AtanValue q11EdgeS003G010082P01
    q11EdgeS003G010082P01LogArgument_exact q11EdgeS003G010082P01AtanArgument_exact q11EdgeS003G010082P01LogValue_exact q11EdgeS003G010082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G010082P01U = N3.frac (316479985761684114167) (158013640971660102500) := rfl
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
  have hInt18 : (0 : Int) * 158013640971660102500 ≤ (316479985761684114167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316479985761684114167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G010082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63205456388664041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63205456388664040 rfl
  have hInt22 : (0 : Int) * 63205456388664041 ≤ (15205845602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15205845602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G010082P01LogValue.lo = N3.frac (771572536329) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G010082P01LogValue.hi = N3.frac (385786268165) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (771572536329 : Int) * (1099511627776 : Int) = (771572536329 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) = N3.frac (771572536329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (385786268165 : Int) * (549755813888 : Int) = (385786268165 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) = N3.frac (385786268165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G010082P01AtanValue.lo = N3.frac (199458570125) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G010082P01AtanValue.hi = N3.frac (797834280501) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((771572536329 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-327939091447 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) - (1 : Rat)) = N3.frac (-327939091447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (316479985761684114167 : Int) * (-327939091447 : Int) * (173737835595562445584770007040000 : Int) = (-103786158991846184664539001229649 : Int) * 158013640971660102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) - (1 : Rat))) = N3.frac (-103786158991846184664539001229649) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (271465368118066321226203136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15205845602500000 : Int) * (199458570125 : Int) * (271465368118066321226203136 : Int) = (94779256919255285166015625 : Int) * 63205456388664041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.lo) = N3.frac (94779256919255285166015625) (271465368118066321226203136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (271465368118066321226203136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173737835595562445584770007040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-103786158991846184664539001229649 : Int) * 271465368118066321226203136 + (94779256919255285166015625 : Int) * 173737835595562445584770007040000) * (173737835595562445584770007040000 : Int) = (-43127434563522802158289001229649 : Int) * 173737835595562445584770007040000 * 271465368118066321226203136 := rfl
  have hBridge57 : ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.lo)) = N3.frac (-43127434563522802158289001229649) (173737835595562445584770007040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((385786268165 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163969545723 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) - (1 : Rat)) = N3.frac (-163969545723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (158013640971660102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (316479985761684114167 : Int) * (-163969545723 : Int) * (86868917797781222792385003520000 : Int) = (-51893079495764852339388658557741 : Int) * 158013640971660102500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) - (1 : Rat))) = N3.frac (-51893079495764852339388658557741) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63205456388664041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15205845602500000 : Int) * (797834280501 : Int) * (1085861472472265284904812544 : Int) = (379117027677496323339140625 : Int) * 63205456388664041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.hi) = N3.frac (379117027677496323339140625) (1085861472472265284904812544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085861472472265284904812544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86868917797781222792385003520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-51893079495764852339388658557741 : Int) * 1085861472472265284904812544 + (379117027677496323339140625 : Int) * 86868917797781222792385003520000) * (86868917797781222792385003520000 : Int) = (-21563717281565146472257408557741 : Int) * 86868917797781222792385003520000 * 1085861472472265284904812544 := rfl
  have hBridge77 : ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.hi)) = N3.frac (-21563717281565146472257408557741) (86868917797781222792385003520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173737835595562445584770007040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-272934882700 : Int) * 173737835595562445584770007040000 ≤ (-43127434563522802158289001229649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84840452251189024891936624869376 rfl
  have hInt80 : (-43127434563522802158289001229649 : Int) * 1099511627776 < ((-272934882700 : Int)+1) * 173737835595562445584770007040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88897383344373420692833382170623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.lo))) = N3.frac (-272934882700) 1099511627776 := root129_rdn_cert (-272934882700 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86868917797781222792385003520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-272934882697 : Int)-1) * 86868917797781222792385003520000 < (-21563717281565146472257408557741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84466612806997634788237701545983 rfl
  have hInt84 : (-21563717281565146472257408557741 : Int) * 1099511627776 ≤ (-272934882697 : Int) * 86868917797781222792385003520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2402304990783588004147301974016 rfl
  have hBridge85 : (rup ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.hi))) = N3.frac (-272934882697) 1099511627776 := root129_rup_cert (-272934882697 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G010082P01.g.lo = N3.frac (-68233720675) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-272934882700 : Int) * 274877906944 = (-68233720675 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.lo))) = q11EdgeS003G010082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G010082P01.g.hi = N3.frac (-272934882697) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-272934882697 : Int) * 1099511627776 = (-272934882697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G010082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G010082Y * q11EdgeS003G010082P01AtanValue.hi))) = q11EdgeS003G010082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G010082P01.l.lo = N3.frac (771572536329) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (771572536329 : Int) * 1099511627776 = (771572536329 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.lo) = q11EdgeS003G010082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G010082P01.l.hi = N3.frac (385786268165) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (385786268165 : Int) * 549755813888 = (385786268165 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G010082P01LogValue.hi) = q11EdgeS003G010082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G010082P01.a.lo = N3.frac (199458570125) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (199458570125 : Int) * 137438953472 = (199458570125 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G010082P01AtanValue.lo = q11EdgeS003G010082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G010082P01.a.hi = N3.frac (797834280501) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (797834280501 : Int) * 549755813888 = (797834280501 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G010082P01AtanValue.hi = q11EdgeS003G010082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G010082P01_exact : edge (q11EdgeS003G010082X - pinnedEdge 1) q11EdgeS003G010082Y = q11EdgeS003G010082P01 := by
  rw [q11EdgeS003G010082P01U_exact]
  exact q11EdgeS003G010082P01AtU_exact

end Li2Lean.P0.Q11Data
end
