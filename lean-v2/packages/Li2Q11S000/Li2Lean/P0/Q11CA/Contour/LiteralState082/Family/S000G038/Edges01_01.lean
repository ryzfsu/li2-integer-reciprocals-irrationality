/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082P01U : Rat := ((317334652383555618167 : Rat) / 156386324479140102500)
def q11EdgeS000G038082P01LogArgument : Rat := ((100812984603557489424493620495469500439889 : Rat) / 24456682484094894851491657823710506250000)
def q11EdgeS000G038082P01AtanArgument : Rat := ((317334652383555618167 : Rat) / 10568964006250000000)
theorem q11EdgeS000G038082P01U_exact : q11EdgeS000G038082X - pinnedEdge 1 = q11EdgeS000G038082P01U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (12 : Int) * 312772648958280205000) * (156386324479140102500 : Int) = (317334652383555618167 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 1) = N3.frac (317334652383555618167) (156386324479140102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P01U = N3.frac (317334652383555618167) (156386324479140102500) := rfl
  have hInt9 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317334652383555618167 : Int) * 156386324479140102500 = (317334652383555618167 : Int) * 156386324479140102500 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 1) = q11EdgeS000G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P01LogArgument_exact : q11EdgeS000G038082P01U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P01LogArgument := by
  have hBridge1 : q11EdgeS000G038082P01U = N3.frac (317334652383555618167) (156386324479140102500) := rfl
  have hInt2 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317334652383555618167 : Int) * (317334652383555618167 : Int) * (24456682484094894851491657823710506250000 : Int) = (100701281603392081374454557995469500439889 : Int) * 156386324479140102500 * 156386324479140102500 := rfl
  have hBridge6 : (q11EdgeS000G038082P01U * q11EdgeS000G038082P01U) = N3.frac (100701281603392081374454557995469500439889) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01U ^ 2) = (q11EdgeS000G038082P01U * q11EdgeS000G038082P01U) := pow_two q11EdgeS000G038082P01U
  have hBridge8 : (q11EdgeS000G038082P01U ^ 2) = N3.frac (100701281603392081374454557995469500439889) (24456682484094894851491657823710506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100701281603392081374454557995469500439889 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 24456682484094894851491657823710506250000) * (24456682484094894851491657823710506250000 : Int) = (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P01U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P01LogArgument = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := rfl
  have hInt23 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 = (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P01U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P01AtanArgument_exact : q11EdgeS000G038082P01U / q11EdgeS000G038082Y = q11EdgeS000G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P01U = N3.frac (317334652383555618167) (156386324479140102500) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317334652383555618167 : Int) * 62554529791656041 * (10568964006250000000 : Int) = (317334652383555618167 : Int) * 156386324479140102500 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P01U / q11EdgeS000G038082Y) = N3.frac (317334652383555618167) (10568964006250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P01AtanArgument = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hInt10 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317334652383555618167 : Int) * 10568964006250000000 = (317334652383555618167 : Int) * 10568964006250000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P01U / q11EdgeS000G038082Y) = q11EdgeS000G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P01LogK : Int := 2
def q11EdgeS000G038082P01LogDown : Rat := ((566537636873 : Rat) / 549755813888)
def q11EdgeS000G038082P01LogUp : Rat := ((1133075273747 : Rat) / 1099511627776)
def q11EdgeS000G038082P01LogY : Rat := ((16781822985 : Rat) / 1116293450761)
theorem q11EdgeS000G038082P01LogK_exact : logRed q11EdgeS000G038082P01LogArgument = q11EdgeS000G038082P01LogK := by
  have hBridge1 : q11EdgeS000G038082P01LogArgument = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := rfl
  have hInt2 : (24456682484094894851491657823710506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9673802846602638413495132325021469130991 : Int) * 100812984603557489424493620495469500439889 + (39876419791058785251978775567747802893450 : Int) * 24456682484094894851491657823710506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P01LogArgument.num = (100812984603557489424493620495469500439889 : Int) ∧ q11EdgeS000G038082P01LogArgument.den = (24456682484094894851491657823710506250000 : Nat) := N3.canonical hInt2 (-9673802846602638413495132325021469130991) (39876419791058785251978775567747802893450) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 100812984603557489424493620495469500439889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (100812984603557489424493620495469500439889 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 100812984603557489424493620495469500439889 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24456682484094894851491657823710506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24456682484094894851491657823710506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24456682484094894851491657823710506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100812984603557489424493620495469500439889 : Int) * 1 * (97826729936379579405966631294842025000000 : Int) = (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P01LogArgument / pow2z (2 : Int)) = N3.frac (100812984603557489424493620495469500439889) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (100812984603557489424493620495469500439889 : Int) * 3 ≤ (4 : Int) * 97826729936379579405966631294842025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88867965934845849350385663692959598680333 rfl
  have hBridge42 : (q11EdgeS000G038082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt45 : (2 : Int) * 97826729936379579405966631294842025000000 ≤ (100812984603557489424493620495469500439889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106785493937913309461547598896724451319667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 100812984603557489424493620495469500439889 : Int) - (Nat.log2 24456682484094894851491657823710506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G038082P01LogDown_exact : rdn (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK) = q11EdgeS000G038082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogArgument = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := rfl
  have hInt10 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100812984603557489424493620495469500439889 : Int) * 1 * (97826729936379579405966631294842025000000 : Int) = (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK) = N3.frac (100812984603557489424493620495469500439889) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97826729936379579405966631294842025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133075273746 : Int) * 97826729936379579405966631294842025000000 ≤ (100812984603557489424493620495469500439889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75016137940901295356688147323926780756864 rfl
  have hInt18 : (100812984603557489424493620495469500439889 : Int) * 1099511627776 < ((1133075273746 : Int)+1) * 97826729936379579405966631294842025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22810591995478284049278483970915244243135 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK)) = N3.frac (1133075273746) 1099511627776 := root129_rdn_cert (1133075273746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P01LogDown = N3.frac (566537636873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133075273746 : Int) * 549755813888 = (566537636873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK)) = q11EdgeS000G038082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P01LogUp_exact : rup (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK) = q11EdgeS000G038082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogArgument = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := rfl
  have hInt10 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (100812984603557489424493620495469500439889 : Int) * 1 * (97826729936379579405966631294842025000000 : Int) = (100812984603557489424493620495469500439889 : Int) * 24456682484094894851491657823710506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK) = N3.frac (100812984603557489424493620495469500439889) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (97826729936379579405966631294842025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133075273747 : Int)-1) * 97826729936379579405966631294842025000000 < (100812984603557489424493620495469500439889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75016137940901295356688147323926780756863 rfl
  have hInt18 : (100812984603557489424493620495469500439889 : Int) * 1099511627776 ≤ (1133075273747 : Int) * 97826729936379579405966631294842025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22810591995478284049278483970915244243136 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK)) = N3.frac (1133075273747) 1099511627776 := root129_rup_cert (1133075273747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P01LogUp = N3.frac (1133075273747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133075273747 : Int) * 1099511627776 = (1133075273747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P01LogArgument / pow2z q11EdgeS000G038082P01LogK)) = q11EdgeS000G038082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P01LogY_exact : logCoordinate q11EdgeS000G038082P01LogDown = q11EdgeS000G038082P01LogY := by
  have hBridge1 : q11EdgeS000G038082P01LogDown = N3.frac (566537636873) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((566537636873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (16781822985 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P01LogDown - (1 : Rat)) = N3.frac (16781822985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((566537636873 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116293450761 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P01LogDown + (1 : Rat)) = N3.frac (1116293450761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16781822985 : Int) * 549755813888 * (1116293450761 : Int) = (16781822985 : Int) * 549755813888 * (1116293450761 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P01LogDown - (1 : Rat)) / (q11EdgeS000G038082P01LogDown + (1 : Rat))) = N3.frac (16781822985) (1116293450761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P01LogDown = ((q11EdgeS000G038082P01LogDown - (1 : Rat)) / (q11EdgeS000G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P01LogDown = N3.frac (16781822985) (1116293450761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt23 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16781822985 : Int) * 1116293450761 = (16781822985 : Int) * 1116293450761 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P01LogDown = q11EdgeS000G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P01LogH0 : Rat := ((231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052 : Rat) / 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277)
def q11EdgeS000G038082P01LogH1 : Rat := ((185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557 : Rat) / 556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511)
def q11EdgeS000G038082P01LogH2 : Rat := ((149015382558456952134543951262697263796524337529377869497427989044562239072 : Rat) / 744956630742206162501559806135626683523400550003343944014199108744202095985)
def q11EdgeS000G038082P01LogH3 : Rat := ((17083723794283327238683128340523936807803686451351 : Rat) / 119565045162655809221167267800933254809696937813357)
def q11EdgeS000G038082P01LogH4 : Rat := ((13709756416575211315062356 : Rat) / 123364995752978212016432979)
def q11EdgeS000G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P01LogP1 : Rat := ((281629582699874310225 : Rat) / 1246111068211901131479121)
def q11EdgeS000G038082P01LogP2 : Rat := ((79315221851705343372234202012919539550625 : Rat) / 1552792794320205314560613867544587724801258932641)
def q11EdgeS000G038082P01LogP3 : Rat := ((22337512831843728024893913151591276074220355870168278342640625 : Rat) / 1934952287642093928575480015936692684476365064943750503932984698036888561)
def q11EdgeS000G038082P01LogP4 : Rat := ((6290904417385236798301273921642082811400280003179255968585585454700163626937890625 : Rat) / 2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881)
def q11EdgeS000G038082P01LogP5 : Rat := ((1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625 : Rat) / 3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601)
def q11EdgeS000G038082P01LogP6 : Rat := ((498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625 : Rat) / 3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721)
theorem q11EdgeS000G038082P01LogH6_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 6 0 = q11EdgeS000G038082P01LogH6 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P01LogH5_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 5 1 = q11EdgeS000G038082P01LogH5 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1246111068211901131479121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH6)) = q11EdgeS000G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 5 0 q11EdgeS000G038082P01LogH6 q11EdgeS000G038082P01LogH5 q11EdgeS000G038082P01LogH6_exact hBridge32
theorem q11EdgeS000G038082P01LogH4_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 4 2 = q11EdgeS000G038082P01LogH4 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH4 = N3.frac (13709756416575211315062356) (123364995752978212016432979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13707221750330912446270331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (1 : Int) * (13707221750330912446270331 : Int) = (281629582699874310225 : Int) * 1246111068211901131479121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH5) = N3.frac (281629582699874310225) (13707221750330912446270331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13707221750330912446270331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (123364995752978212016432979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13707221750330912446270331 + (281629582699874310225 : Int) * 9) * (123364995752978212016432979 : Int) = (13709756416575211315062356 : Int) * 9 * 13707221750330912446270331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH5)) = N3.frac (13709756416575211315062356) (123364995752978212016432979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123364995752978212016432979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (123364995752978212016432979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13709756416575211315062356 : Int) * 123364995752978212016432979 = (13709756416575211315062356 : Int) * 123364995752978212016432979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH5)) = q11EdgeS000G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 4 1 q11EdgeS000G038082P01LogH5 q11EdgeS000G038082P01LogH4 q11EdgeS000G038082P01LogH5_exact hBridge32
theorem q11EdgeS000G038082P01LogH3_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 3 3 = q11EdgeS000G038082P01LogH3 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH3 = N3.frac (17083723794283327238683128340523936807803686451351) (119565045162655809221167267800933254809696937813357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH4 = N3.frac (13709756416575211315062356) (123364995752978212016432979) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123364995752978212016432979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17080720737522258460166752542990464972813848259051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (13709756416575211315062356 : Int) * (17080720737522258460166752542990464972813848259051 : Int) = (429008108724111216625113933353119284262598900 : Int) * 1246111068211901131479121 * 123364995752978212016432979 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH4) = N3.frac (429008108724111216625113933353119284262598900) (17080720737522258460166752542990464972813848259051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17080720737522258460166752542990464972813848259051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119565045162655809221167267800933254809696937813357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17080720737522258460166752542990464972813848259051 + (429008108724111216625113933353119284262598900 : Int) * 7) * (119565045162655809221167267800933254809696937813357 : Int) = (17083723794283327238683128340523936807803686451351 : Int) * 7 * 17080720737522258460166752542990464972813848259051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH4)) = N3.frac (17083723794283327238683128340523936807803686451351) (119565045162655809221167267800933254809696937813357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119565045162655809221167267800933254809696937813357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119565045162655809221167267800933254809696937813357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17083723794283327238683128340523936807803686451351 : Int) * 119565045162655809221167267800933254809696937813357 = (17083723794283327238683128340523936807803686451351 : Int) * 119565045162655809221167267800933254809696937813357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH4)) = q11EdgeS000G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 3 2 q11EdgeS000G038082P01LogH4 q11EdgeS000G038082P01LogH3 q11EdgeS000G038082P01LogH4_exact hBridge32
theorem q11EdgeS000G038082P01LogH2_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 2 4 = q11EdgeS000G038082P01LogH2 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH2 = N3.frac (149015382558456952134543951262697263796524337529377869497427989044562239072) (744956630742206162501559806135626683523400550003343944014199108744202095985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH3 = N3.frac (17083723794283327238683128340523936807803686451351) (119565045162655809221167267800933254809696937813357) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119565045162655809221167267800933254809696937813357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148991326148441232500311961227125336704680110000668788802839821748840419197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (17083723794283327238683128340523936807803686451351 : Int) * (148991326148441232500311961227125336704680110000668788802839821748840419197 : Int) = (4811282003143926846398007114385418368845505741816138917633459144363975 : Int) * 1246111068211901131479121 * 119565045162655809221167267800933254809696937813357 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH3) = N3.frac (4811282003143926846398007114385418368845505741816138917633459144363975) (148991326148441232500311961227125336704680110000668788802839821748840419197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148991326148441232500311961227125336704680110000668788802839821748840419197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (744956630742206162501559806135626683523400550003343944014199108744202095985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148991326148441232500311961227125336704680110000668788802839821748840419197 + (4811282003143926846398007114385418368845505741816138917633459144363975 : Int) * 5) * (744956630742206162501559806135626683523400550003343944014199108744202095985 : Int) = (149015382558456952134543951262697263796524337529377869497427989044562239072 : Int) * 5 * 148991326148441232500311961227125336704680110000668788802839821748840419197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH3)) = N3.frac (149015382558456952134543951262697263796524337529377869497427989044562239072) (744956630742206162501559806135626683523400550003343944014199108744202095985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (744956630742206162501559806135626683523400550003343944014199108744202095985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (744956630742206162501559806135626683523400550003343944014199108744202095985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149015382558456952134543951262697263796524337529377869497427989044562239072 : Int) * 744956630742206162501559806135626683523400550003343944014199108744202095985 = (149015382558456952134543951262697263796524337529377869497427989044562239072 : Int) * 744956630742206162501559806135626683523400550003343944014199108744202095985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH3)) = q11EdgeS000G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 2 3 q11EdgeS000G038082P01LogH3 q11EdgeS000G038082P01LogH2 q11EdgeS000G038082P01LogH3_exact hBridge32
theorem q11EdgeS000G038082P01LogH1_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 1 5 = q11EdgeS000G038082P01LogH1 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH1 = N3.frac (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557) (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH2 = N3.frac (149015382558456952134543951262697263796524337529377869497427989044562239072) (744956630742206162501559806135626683523400550003343944014199108744202095985) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (744956630742206162501559806135626683523400550003343944014199108744202095985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (149015382558456952134543951262697263796524337529377869497427989044562239072 : Int) * (185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837 : Int) = (8393428001160072015132035174052318376097029500762587517481922343522624801400656352319508822240 : Int) * 1246111068211901131479121 * 744956630742206162501559806135626683523400550003343944014199108744202095985 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH2) = N3.frac (8393428001160072015132035174052318376097029500762587517481922343522624801400656352319508822240) (185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837 + (8393428001160072015132035174052318376097029500762587517481922343522624801400656352319508822240 : Int) * 3) * (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 : Int) = (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557 : Int) * 3 * 185659740581141861357629492567325118084566506372869911879002337799729487527564473398484582293085837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH2)) = N3.frac (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557) (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557 : Int) * 556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 = (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557 : Int) * 556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH2)) = q11EdgeS000G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 1 4 q11EdgeS000G038082P01LogH2 q11EdgeS000G038082P01LogH1 q11EdgeS000G038082P01LogH2_exact hBridge32
theorem q11EdgeS000G038082P01LogH0_exact : hsum (q11EdgeS000G038082P01LogY ^ 2) 0 6 = q11EdgeS000G038082P01LogH0 := by
  have hBridge1 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt2 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge6 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge8 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P01LogH0 = N3.frac (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052) (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P01LogH1 = N3.frac (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557) (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511) := rfl
  have hInt19 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (281629582699874310225 : Int) * (185684920865145341573674888672847275039694797461372199641554783566760055401968675367541540819552557 : Int) * (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) = (17431455592303355608772862426359413849193643840599389866423524277377083297496213011130010762853869430019733674503331775 : Int) * 1246111068211901131479121 * 556979221743425584072888477701975354253699519118609735637007013399188462582693420195453746879257511 := rfl
  have hBridge23 : ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH1) = N3.frac (17431455592303355608772862426359413849193643840599389866423524277377083297496213011130010762853869430019733674503331775) (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 + (17431455592303355608772862426359413849193643840599389866423524277377083297496213011130010762853869430019733674503331775 : Int) * 1) * (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) = (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052 : Int) * 1 * 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH1)) = N3.frac (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052) (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052 : Int) * 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 = (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052 : Int) * 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P01LogY ^ 2) * q11EdgeS000G038082P01LogH1)) = q11EdgeS000G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 0 5 q11EdgeS000G038082P01LogH1 q11EdgeS000G038082P01LogH0 q11EdgeS000G038082P01LogH1_exact hBridge32
theorem q11EdgeS000G038082P01LogP0_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P01LogP0 := by
  have hBridge1 : q11EdgeS000G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P01LogP1_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P01LogP1 := by
  have hBridge1 : q11EdgeS000G038082P01LogP1 = N3.frac (281629582699874310225) (1246111068211901131479121) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (281629582699874310225 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP0 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (281629582699874310225 : Int) * 1246111068211901131479121 = (281629582699874310225 : Int) * 1246111068211901131479121 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP0 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 0 q11EdgeS000G038082P01LogP0 q11EdgeS000G038082P01LogP1 q11EdgeS000G038082P01LogP0_exact hBridge19
theorem q11EdgeS000G038082P01LogP2_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P01LogP2 := by
  have hBridge1 : q11EdgeS000G038082P01LogP2 = N3.frac (79315221851705343372234202012919539550625) (1552792794320205314560613867544587724801258932641) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP1 = N3.frac (281629582699874310225) (1246111068211901131479121) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1552792794320205314560613867544587724801258932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (281629582699874310225 : Int) * (281629582699874310225 : Int) * (1552792794320205314560613867544587724801258932641 : Int) = (79315221851705343372234202012919539550625 : Int) * 1246111068211901131479121 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP1 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (79315221851705343372234202012919539550625) (1552792794320205314560613867544587724801258932641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1552792794320205314560613867544587724801258932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1552792794320205314560613867544587724801258932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79315221851705343372234202012919539550625 : Int) * 1552792794320205314560613867544587724801258932641 = (79315221851705343372234202012919539550625 : Int) * 1552792794320205314560613867544587724801258932641 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP1 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 1 q11EdgeS000G038082P01LogP1 q11EdgeS000G038082P01LogP2 q11EdgeS000G038082P01LogP1_exact hBridge19
theorem q11EdgeS000G038082P01LogP3_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P01LogP3 := by
  have hBridge1 : q11EdgeS000G038082P01LogP3 = N3.frac (22337512831843728024893913151591276074220355870168278342640625) (1934952287642093928575480015936692684476365064943750503932984698036888561) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP2 = N3.frac (79315221851705343372234202012919539550625) (1552792794320205314560613867544587724801258932641) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (1552792794320205314560613867544587724801258932641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1934952287642093928575480015936692684476365064943750503932984698036888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79315221851705343372234202012919539550625 : Int) * (281629582699874310225 : Int) * (1934952287642093928575480015936692684476365064943750503932984698036888561 : Int) = (22337512831843728024893913151591276074220355870168278342640625 : Int) * 1552792794320205314560613867544587724801258932641 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP2 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (22337512831843728024893913151591276074220355870168278342640625) (1934952287642093928575480015936692684476365064943750503932984698036888561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1934952287642093928575480015936692684476365064943750503932984698036888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1934952287642093928575480015936692684476365064943750503932984698036888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22337512831843728024893913151591276074220355870168278342640625 : Int) * 1934952287642093928575480015936692684476365064943750503932984698036888561 = (22337512831843728024893913151591276074220355870168278342640625 : Int) * 1934952287642093928575480015936692684476365064943750503932984698036888561 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP2 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 2 q11EdgeS000G038082P01LogP2 q11EdgeS000G038082P01LogP3 q11EdgeS000G038082P01LogP2_exact hBridge19
theorem q11EdgeS000G038082P01LogP4_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P01LogP4 := by
  have hBridge1 : q11EdgeS000G038082P01LogP4 = N3.frac (6290904417385236798301273921642082811400280003179255968585585454700163626937890625) (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP3 = N3.frac (22337512831843728024893913151591276074220355870168278342640625) (1934952287642093928575480015936692684476365064943750503932984698036888561) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (1934952287642093928575480015936692684476365064943750503932984698036888561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22337512831843728024893913151591276074220355870168278342640625 : Int) * (281629582699874310225 : Int) * (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 : Int) = (6290904417385236798301273921642082811400280003179255968585585454700163626937890625 : Int) * 1934952287642093928575480015936692684476365064943750503932984698036888561 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP3 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (6290904417385236798301273921642082811400280003179255968585585454700163626937890625) (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6290904417385236798301273921642082811400280003179255968585585454700163626937890625 : Int) * 2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 = (6290904417385236798301273921642082811400280003179255968585585454700163626937890625 : Int) * 2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP3 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 3 q11EdgeS000G038082P01LogP3 q11EdgeS000G038082P01LogP4 q11EdgeS000G038082P01LogP3_exact hBridge19
theorem q11EdgeS000G038082P01LogP5_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P01LogP5 := by
  have hBridge1 : q11EdgeS000G038082P01LogP5 = N3.frac (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625) (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP4 = N3.frac (6290904417385236798301273921642082811400280003179255968585585454700163626937890625) (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6290904417385236798301273921642082811400280003179255968585585454700163626937890625 : Int) * (281629582699874310225 : Int) * (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 : Int) = (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625 : Int) * 2411165462092751446202980422952274260838526056790518336090939451944538799059278875304994575234881 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP4 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625) (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625 : Int) * 3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 = (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625 : Int) * 3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP4 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 4 q11EdgeS000G038082P01LogP4 q11EdgeS000G038082P01LogP5 q11EdgeS000G038082P01LogP4_exact hBridge19
theorem q11EdgeS000G038082P01LogP6_exact : (q11EdgeS000G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P01LogP6 := by
  have hBridge1 : q11EdgeS000G038082P01LogP6 = N3.frac (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625) (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721) := rfl
  have hBridge2 : q11EdgeS000G038082P01LogP5 = N3.frac (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625) (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601) := rfl
  have hBridge3 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hInt4 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge8 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge10 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge9.trans hBridge8
  have hInt11 : (3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1771704785873000162285504186928952073432079098939432263100706140875037906572192079278259180088369140625 : Int) * (281629582699874310225 : Int) * (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 : Int) = (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625 : Int) * 3004579969604040709287372145343788565053069738292250731993960013935382044088990316565307919545760988219048180431522419601 * 1246111068211901131479121 := rfl
  have hBridge15 : (q11EdgeS000G038082P01LogP5 * (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625) (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625 : Int) * 3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 = (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625 : Int) * 3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 := rfl
  have hBridge19 : (q11EdgeS000G038082P01LogP5 * (q11EdgeS000G038082P01LogY ^ 2)) = q11EdgeS000G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01LogY ^ 2) 5 q11EdgeS000G038082P01LogP5 q11EdgeS000G038082P01LogP6 q11EdgeS000G038082P01LogP5_exact hBridge19
def q11EdgeS000G038082P01LogPositive : QI := ⟨((194663540821 : Rat) / 137438953472), ((778654163285 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P01LogPositive_exact : logPos q11EdgeS000G038082P01LogArgument q11EdgeS000G038082P01LogK = q11EdgeS000G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P01LogArgument q11EdgeS000G038082P01LogK q11EdgeS000G038082P01LogDown q11EdgeS000G038082P01LogUp q11EdgeS000G038082P01LogY q11EdgeS000G038082P01LogH0 q11EdgeS000G038082P01LogP6 q11EdgeS000G038082P01LogPositive
    q11EdgeS000G038082P01LogDown_exact q11EdgeS000G038082P01LogUp_exact q11EdgeS000G038082P01LogY_exact q11EdgeS000G038082P01LogH0_exact q11EdgeS000G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01LogDown = N3.frac (566537636873) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G038082P01LogUp = N3.frac (1133075273747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P01LogY = N3.frac (16781822985) (1116293450761) := rfl
  have hBridge7 : q11EdgeS000G038082P01LogH0 = N3.frac (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052) (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277) := rfl
  have hBridge8 : q11EdgeS000G038082P01LogP6 = N3.frac (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625) (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (566537636873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566537636872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116293450761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116293450760 rfl
  have hInt15 : (0 : Int) * 1116293450761 ≤ (16781822985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16781822985 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G038082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16781822985 : Int) * (231370089115103437970736428053898078922935563492343905753401344597301794478149750588539839815786449962296729626901729641052 : Int) * (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) = (3882811879553341185989826345691705599716264083089743829097104426692904823555159564698775161408783211828823640643069920826462253180220 : Int) * 1116293450761 * 231352657659511134615127655191471719509086369848503306363534921073024417394852254375528709805023596092866709893227226309277 := rfl
  have hBridge21 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0) = N3.frac (3882811879553341185989826345691705599716264083089743829097104426692904823555159564698775161408783211828823640643069920826462253180220) (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3882811879553341185989826345691705599716264083089743829097104426692904823555159564698775161408783211828823640643069920826462253180220 : Int) * (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) = (7765623759106682371979652691383411199432528166179487658194208853385809647110319129397550322817566423657647281286139841652924506360440 : Int) * 1 * 258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) = N3.frac (7765623759106682371979652691383411199432528166179487658194208853385809647110319129397550322817566423657647281286139841652924506360440) (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4179447728175253737995411292581278110467666448978170703953957898938658881848540006575624107039861237706966447030057063768075034598514739774097521580824648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16781822985 : Int) * (498964479512783205725596021854930938481959535500608859332240578550187469917420340893787920227030283639039375590097900390625 : Int) * (4179447728175253737995411292581278110467666448978170703953957898938658881848540006575624107039861237706966447030057063768075034598514739774097521580824648681 : Int) = (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 1116293450761 * 3744040355451372600544164031032493546255188418670710929411569047239733277033116142313137036448224212880464201440959638768376495889839921932650721 := rfl
  have hBridge31 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) = N3.frac (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625) (4179447728175253737995411292581278110467666448978170703953957898938658881848540006575624107039861237706966447030057063768075034598514739774097521580824648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116293450761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (16781822985 : Int) * (16781822985 : Int) * (1246111068211901131479121 : Int) = (281629582699874310225 : Int) * 1116293450761 * 1116293450761 := rfl
  have hBridge36 : (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) = N3.frac (281629582699874310225) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G038082P01LogY ^ 2) = (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogY) := pow_two q11EdgeS000G038082P01LogY
  have hBridge38 : (q11EdgeS000G038082P01LogY ^ 2) = N3.frac (281629582699874310225) (1246111068211901131479121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1246111068211901131479121 - (281629582699874310225 : Int) * 1) * (1246111068211901131479121 : Int) = (1245829438629201257168896 : Int) * 1 * 1246111068211901131479121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2)) = N3.frac (1245829438629201257168896) (1246111068211901131479121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4179447728175253737995411292581278110467666448978170703953957898938658881848540006575624107039861237706966447030057063768075034598514739774097521580824648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1246111068211901131479121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4178503144542519503996696306810366059272657110407272092313278881641447451712945914239414011008740147827443498690965155616094420682036132994290124557916307456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1245829438629201257168896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 1246111068211901131479121 * (4178503144542519503996696306810366059272657110407272092313278881641447451712945914239414011008740147827443498690965155616094420682036132994290124557916307456 : Int) = (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 4179447728175253737995411292581278110467666448978170703953957898938658881848540006575624107039861237706966447030057063768075034598514739774097521580824648681 * (1245829438629201257168896 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))) = N3.frac (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625) (4178503144542519503996696306810366059272657110407272092313278881641447451712945914239414011008740147827443498690965155616094420682036132994290124557916307456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4178503144542519503996696306810366059272657110407272092313278881641447451712945914239414011008740147827443498690965155616094420682036132994290124557916307456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * (2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 : Int) = (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 1 * 4178503144542519503996696306810366059272657110407272092313278881641447451712945914239414011008740147827443498690965155616094420682036132994290124557916307456 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2)))) = N3.frac (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625) (2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G038082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G038082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G038082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G038082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133075273747 : Int) * 549755813888 - (566537636873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133075273746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (566537636873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1133075273746 : Int) = (1 : Int) * 1099511627776 * (566537636873 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) / q11EdgeS000G038082P01LogDown) = N3.frac (1) (1133075273746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7765623759106682371979652691383411199432528166179487658194208853385809647110319129397550322817566423657647281286139841652924506360440 : Int) * 2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 - (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797) * (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) = (4837321344206732856728600335869436011041997730491615369100067733932916257836586414846659089626956689438575647079580349038028462607061618856308316654695733995 : Int) * 258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 * 2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) = N3.frac (4837321344206732856728600335869436011041997730491615369100067733932916257836586414846659089626956689438575647079580349038028462607061618856308316654695733995) (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G038082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4837321344206732856728600335869436011041997730491615369100067733932916257836586414846659089626956689438575647079580349038028462607061618856308316654695733995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) * (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Int) = (108649149995539777485004212843802172810086028458492259318374828579158031218102301604413202164536946450987652526990907675997699347863992379629290579331605493200862608925572327 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogK : Rat) * L2.lo)) = N3.frac (108649149995539777485004212843802172810086028458492259318374828579158031218102301604413202164536946450987652526990907675997699347863992379629290579331605493200862608925572327) (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7765623759106682371979652691383411199432528166179487658194208853385809647110319129397550322817566423657647281286139841652924506360440 : Int) * 2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 + (8373533570986186803167790922389642359004169540704041237036426692663234058719160728717905563381323232264700436597952883175631103515625 : Int) * 258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797) * (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) = (4837321344206732856729889860039367883809685570293663374023354376042184680187090024557329227671999440190798204536341072815797226474297703600317363844637140245 : Int) * 258257456561463982251823245846210521948940308692576460651668367382734203764511216914619104622075965575535656603531318319459508557009797 * 2089251572271259751998348153405183029636328555203636046156639440820723725856472957119707005504370073913721749345482577808047210341018066497145062278958153728 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) = N3.frac (4837321344206732856729889860039367883809685570293663374023354376042184680187090024557329227671999440190798204536341072815797226474297703600317363844637140245) (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133075273746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4837321344206732856729889860039367883809685570293663374023354376042184680187090024557329227671999440190798204536341072815797226474297703600317363844637140245 : Int) * 1133075273746 + (1 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) * (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) = (4837321344348711394954482297499016559301786951068292341407771709351413030362649259146663725217401178257821399643483148053436068111909770115336785241961800981 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 * 1133075273746 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) / q11EdgeS000G038082P01LogDown)) = N3.frac (4837321344348711394954482297499016559301786951068292341407771709351413030362649259146663725217401178257821399643483148053436068111909770115336785241961800981) (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G038082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4837321344348711394954482297499016559301786951068292341407771709351413030362649259146663725217401178257821399643483148053436068111909770115336785241961800981 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056) * (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Int) = (108649149995607478127851095999510178023855719370834843527278951204947605232591563860170722882812179397486371089790159132448219269597873599608322971346959100963466530620785433 : Int) * 160872371064887000903872807812199093281997298750679975554061236943195726890948417698217439423836495691356574699602158491219635196258391120280169795479777837056 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) / q11EdgeS000G038082P01LogDown)) + ((q11EdgeS000G038082P01LogK : Rat) * L2.hi)) = N3.frac (108649149995607478127851095999510178023855719370834843527278951204947605232591563860170722882812179397486371089790159132448219269597873599608322971346959100963466530620785433) (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557308326568 : Int) * 76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 ≤ (108649149995539777485004212843802172810086028458492259318374828579158031218102301604413202164536946450987652526990907675997699347863992379629290579331605493200862608925572327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66720875536812868626200178791930287096911396487774398695476345175043646270201445968370586481210944454750684565183669032354592084317661556576816552568643667090135692190154752 rfl
  have hInt114 : (108649149995539777485004212843802172810086028458492259318374828579158031218102301604413202164536946450987652526990907675997699347863992379629290579331605493200862608925572327 : Int) * 1099511627776 < ((1557308326568 : Int)+1) * 76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9989048715166482848501134137318090360706028835082492723963560441333100332309205476168216344638824990361817866496132189120835159991950298110001472772284332909864307809845247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogK : Rat) * L2.lo))) = N3.frac (1557308326568) 1099511627776 := root129_rdn_cert (1557308326568 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557308326570 : Int)-1) * 76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 < (108649149995607478127851095999510178023855719370834843527278951204947605232591563860170722882812179397486371089790159132448219269597873599608322971346959100963466530620785433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64448595302891626412083344208489613841483264059442608675042281479386651769000027428677871845751941891150430129753802158015025309390687636122388982522582990555139217458987007 rfl
  have hInt118 : (108649149995607478127851095999510178023855719370834843527278951204947605232591563860170722882812179397486371089790159132448219269597873599608322971346959100963466530620785433 : Int) * 1099511627776 ≤ (1557308326570 : Int) * 76709924251979351474701312929248377457617425322856891419439905616376746602510651444538802825849769445112502431679801221475427244309611854686818025340928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12261328949087725062617968720758763616134161263414282744397624136990094833510624015860930980097827553962072301925999063460401934918924218564429042818345009444860782541012992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) / q11EdgeS000G038082P01LogDown)) + ((q11EdgeS000G038082P01LogK : Rat) * L2.hi))) = N3.frac (1557308326570) 1099511627776 := root129_rup_cert (1557308326570 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G038082P01LogPositive.lo = N3.frac (194663540821) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G038082P01LogPositive.hi = N3.frac (778654163285) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557308326568 : Int) * 137438953472 = (194663540821 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogK : Rat) * L2.lo))) = q11EdgeS000G038082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557308326570 : Int) * 549755813888 = (778654163285 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P01LogY * q11EdgeS000G038082P01LogP6) / ((1 : Rat) - (q11EdgeS000G038082P01LogY ^ 2))))) + ((q11EdgeS000G038082P01LogUp - q11EdgeS000G038082P01LogDown) / q11EdgeS000G038082P01LogDown)) + ((q11EdgeS000G038082P01LogK : Rat) * L2.hi))) = q11EdgeS000G038082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G038082P01LogValue : QI := ⟨((194663540821 : Rat) / 137438953472), ((778654163285 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P01LogValue_exact : logI q11EdgeS000G038082P01LogArgument = q11EdgeS000G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P01LogArgument q11EdgeS000G038082P01LogK q11EdgeS000G038082P01LogPositive q11EdgeS000G038082P01LogValue q11EdgeS000G038082P01LogK_exact q11EdgeS000G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01LogArgument = N3.frac (100812984603557489424493620495469500439889) (24456682484094894851491657823710506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24456682484094894851491657823710506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24456682484094894851491657823710506249999 rfl
  have hInt7 : (0 : Int) * 24456682484094894851491657823710506250000 < (100812984603557489424493620495469500439889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100812984603557489424493620495469500439888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P01LogPositive.lo = N3.frac (194663540821) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G038082P01LogPositive.hi = N3.frac (778654163285) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G038082P01LogValue.lo = N3.frac (194663540821) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G038082P01LogValue.hi = N3.frac (778654163285) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194663540821 : Int) * 137438953472 = (194663540821 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G038082P01LogPositive.lo = q11EdgeS000G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778654163285 : Int) * 549755813888 = (778654163285 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G038082P01LogPositive.hi = q11EdgeS000G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P01AtanMagnitude : Rat := ((317334652383555618167 : Rat) / 10568964006250000000)
def q11EdgeS000G038082P01AtanReduced : Rat := ((10568964006250000000 : Rat) / 317334652383555618167)
def q11EdgeS000G038082P01AtanRatio : Rat := ((10568964006250000000 : Rat) / 317334652383555618167)
def q11EdgeS000G038082P01AtanDown : Rat := ((36619697001 : Rat) / 1099511627776)
def q11EdgeS000G038082P01AtanUp : Rat := ((18309848501 : Rat) / 549755813888)
def q11EdgeS000G038082P01AtanIndex : Nat := 0
theorem q11EdgeS000G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P01AtanArgument = q11EdgeS000G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P01AtanArgument = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10568964006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10568964006249999999 rfl
  have hInt5 : (0 : Int) * 10568964006250000000 ≤ (317334652383555618167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317334652383555618167 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P01AtanMagnitude = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hInt8 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317334652383555618167 : Int) * 10568964006250000000 = (317334652383555618167 : Int) * 10568964006250000000 := rfl
  have hBridge11 : q11EdgeS000G038082P01AtanArgument = q11EdgeS000G038082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P01AtanMagnitude = q11EdgeS000G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P01AtanMagnitude = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10568964006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10568964006249999999 rfl
  have hInt5 : (1 : Int) * 10568964006250000000 < (317334652383555618167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306765688377305618166 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10568964006250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10568964006250000000 * (317334652383555618167 : Int) = (10568964006250000000 : Int) * 1 * (317334652383555618167 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P01AtanMagnitude) = N3.frac (10568964006250000000) (317334652383555618167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P01AtanReduced = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hInt14 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10568964006250000000 : Int) * 317334652383555618167 = (10568964006250000000 : Int) * 317334652383555618167 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P01AtanMagnitude) = q11EdgeS000G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P01AtanIndex_exact : atIdx q11EdgeS000G038082P01AtanReduced = q11EdgeS000G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P01AtanReduced = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317334652383555618167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317334652383555618166 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10568964006250000000 : Int) * 8 < (1 : Int) * 317334652383555618167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232782940333555618166 rfl
  have hBridge13 : q11EdgeS000G038082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P01AtanIndex]
theorem q11EdgeS000G038082P01AtanRatio_exact : (q11EdgeS000G038082P01AtanReduced - (q11EdgeS000G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P01AtanReduced * ((q11EdgeS000G038082P01AtanIndex : Rat) / 4)) = q11EdgeS000G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P01AtanReduced = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10568964006250000000 : Int) * 1 - (0 : Int) * 317334652383555618167) * (317334652383555618167 : Int) = (10568964006250000000 : Int) * 317334652383555618167 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P01AtanReduced - ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (10568964006250000000) (317334652383555618167) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10568964006250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317334652383555618167 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P01AtanReduced * ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P01AtanReduced * ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10568964006250000000 : Int) * 1 * (317334652383555618167 : Int) = (10568964006250000000 : Int) * 317334652383555618167 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P01AtanReduced - ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P01AtanReduced * ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10568964006250000000) (317334652383555618167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P01AtanRatio = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hInt35 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317334652383555618167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10568964006250000000 : Int) * 317334652383555618167 = (10568964006250000000 : Int) * 317334652383555618167 := rfl
  have hBridge38 : ((q11EdgeS000G038082P01AtanReduced - ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P01AtanReduced * ((q11EdgeS000G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P01AtanDown_exact : rdn q11EdgeS000G038082P01AtanRatio = q11EdgeS000G038082P01AtanDown := by
  have hBridge1 : q11EdgeS000G038082P01AtanRatio = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hInt2 : 0 < (317334652383555618167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36619697001 : Int) * 317334652383555618167 ≤ (10568964006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214422565293208982833 rfl
  have hInt4 : (10568964006250000000 : Int) * 1099511627776 < ((36619697001 : Int)+1) * 317334652383555618167 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102912087090346635333 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P01AtanRatio) = N3.frac (36619697001) 1099511627776 := root129_rdn_cert (36619697001 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36619697001 : Int) * 1099511627776 = (36619697001 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P01AtanRatio) = q11EdgeS000G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P01AtanUp_exact : rup q11EdgeS000G038082P01AtanRatio = q11EdgeS000G038082P01AtanUp := by
  have hBridge1 : q11EdgeS000G038082P01AtanRatio = N3.frac (10568964006250000000) (317334652383555618167) := rfl
  have hInt2 : 0 < (317334652383555618167 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36619697002 : Int)-1) * 317334652383555618167 < (10568964006250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214422565293208982832 rfl
  have hInt4 : (10568964006250000000 : Int) * 1099511627776 ≤ (36619697002 : Int) * 317334652383555618167 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102912087090346635334 rfl
  have hBridge5 : (rup q11EdgeS000G038082P01AtanRatio) = N3.frac (36619697002) 1099511627776 := root129_rup_cert (36619697002 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P01AtanUp = N3.frac (18309848501) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36619697002 : Int) * 549755813888 = (18309848501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P01AtanRatio) = q11EdgeS000G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P01AtanH0 : Rat := ((993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G038082P01AtanH1 : Rat := ((821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G038082P01AtanH2 : Rat := ((135939523671447045812370490439493347264153449211930657317258169442479097677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G038082P01AtanH3 : Rat := ((16062660569877937008345373462732240272817374615015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G038082P01AtanH4 : Rat := ((13286114995884915486221927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P01AtanP1 : Rat := ((1341002208445048394001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082P01AtanP2 : Rat := ((1798286923054497022242457981418869332788001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082P01AtanP3 : Rat := ((2411506735233931318214965025579769448397388232740778256853182001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082P01AtanP4 : Rat := ((3233835857628810493885074572158354373150499958463704810302687164922227129591609576001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082P01AtanP5 : Rat := ((4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082P01AtanP6 : Rat := ((5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082P01AtanH6_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 6 0 = q11EdgeS000G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P01AtanH5_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 5 1 = q11EdgeS000G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1341002208445048394001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH6)) = q11EdgeS000G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 5 0 q11EdgeS000G038082P01AtanH6 q11EdgeS000G038082P01AtanH5 q11EdgeS000G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d6e819adcdbcb9db : q11EdgeS000G038082P01AtanH4 = N3.frac (13286114995884915486221927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanH4_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 4 2 = q11EdgeS000G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH4 = N3.frac (13286114995884915486221927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6e819adcdbcb9db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1341002208445048394001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1341002208445048394001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH5) = N3.frac (-1341002208445048394001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1341002208445048394001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286114995884915486221927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH5)) = N3.frac (13286114995884915486221927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286114995884915486221927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286114995884915486221927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH5)) = q11EdgeS000G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 4 1 q11EdgeS000G038082P01AtanH5 q11EdgeS000G038082P01AtanH4 q11EdgeS000G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_92b87e796d716b78 : q11EdgeS000G038082P01AtanH3 = N3.frac (16062660569877937008345373462732240272817374615015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanH3_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 3 3 = q11EdgeS000G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH3 = N3.frac (16062660569877937008345373462732240272817374615015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92b87e796d716b78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH4 = N3.frac (13286114995884915486221927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d6e819adcdbcb9db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1341002208445048394001 : Int) * (13286114995884915486221927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1979634394570727413594242449553277628269051103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH4) = N3.frac (-1979634394570727413594242449553277628269051103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1979634394570727413594242449553277628269051103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16062660569877937008345373462732240272817374615015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH4)) = N3.frac (16062660569877937008345373462732240272817374615015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16062660569877937008345373462732240272817374615015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16062660569877937008345373462732240272817374615015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH4)) = q11EdgeS000G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 3 2 q11EdgeS000G038082P01AtanH4 q11EdgeS000G038082P01AtanH3 q11EdgeS000G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd8439634f39203f : q11EdgeS000G038082P01AtanH2 = N3.frac (135939523671447045812370490439493347264153449211930657317258169442479097677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanH2_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 2 4 = q11EdgeS000G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH2 = N3.frac (135939523671447045812370490439493347264153449211930657317258169442479097677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd8439634f39203f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH3 = N3.frac (16062660569877937008345373462732240272817374615015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_92b87e796d716b78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1341002208445048394001 : Int) * (16062660569877937008345373462732240272817374615015 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-21540063297709513108683423542275690912562169498400491621101611410525015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH3) = N3.frac (-21540063297709513108683423542275690912562169498400491621101611410525015) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-21540063297709513108683423542275690912562169498400491621101611410525015 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135939523671447045812370490439493347264153449211930657317258169442479097677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH3)) = N3.frac (135939523671447045812370490439493347264153449211930657317258169442479097677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135939523671447045812370490439493347264153449211930657317258169442479097677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135939523671447045812370490439493347264153449211930657317258169442479097677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH3)) = q11EdgeS000G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 2 3 q11EdgeS000G038082P01AtanH3 q11EdgeS000G038082P01AtanH2 q11EdgeS000G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_31b09de64c80f45e : q11EdgeS000G038082P01AtanH1 = N3.frac (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanH1_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 1 5 = q11EdgeS000G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH1 = N3.frac (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b09de64c80f45e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH2 = N3.frac (135939523671447045812370490439493347264153449211930657317258169442479097677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd8439634f39203f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1341002208445048394001 : Int) * (135939523671447045812370490439493347264153449211930657317258169442479097677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-182295201458378421680704412311914828231441773508050151093929019856024626429777126785160459835677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH2) = N3.frac (-182295201458378421680704412311914828231441773508050151093929019856024626429777126785160459835677) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-182295201458378421680704412311914828231441773508050151093929019856024626429777126785160459835677 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH2)) = N3.frac (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH2)) = q11EdgeS000G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 1 4 q11EdgeS000G038082P01AtanH2 q11EdgeS000G038082P01AtanH1 q11EdgeS000G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8c310fa4a9ce664 : q11EdgeS000G038082P01AtanH0 = N3.frac (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanH0_exact : hsum (-q11EdgeS000G038082P01AtanDown ^ 2) 0 6 = q11EdgeS000G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge8 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (-1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P01AtanH0 = N3.frac (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8c310fa4a9ce664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P01AtanH1 = N3.frac (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31b09de64c80f45e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1341002208445048394001 : Int) * (821808123225175246457041243638341819637346915786787165976329231951986520546257280378484922091074729 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-367348836054346824034725545597855968103961252742782965303906732445307209300076598144778382694212624230742682265842100243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH1) = N3.frac (-367348836054346824034725545597855968103961252742782965303906732445307209300076598144778382694212624230742682265842100243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-367348836054346824034725545597855968103961252742782965303906732445307209300076598144778382694212624230742682265842100243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH1)) = N3.frac (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P01AtanDown ^ 2)) * q11EdgeS000G038082P01AtanH1)) = q11EdgeS000G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P01AtanDown ^ 2) 0 5 q11EdgeS000G038082P01AtanH1 q11EdgeS000G038082P01AtanH0 q11EdgeS000G038082P01AtanH1_exact hBridge33
theorem q11EdgeS000G038082P01AtanP0_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04cbbf5d190d0690 : q11EdgeS000G038082P01AtanP1 = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP1_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP1 = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04cbbf5d190d0690
  have hBridge2 : q11EdgeS000G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP0 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1341002208445048394001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1341002208445048394001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP0 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 0 q11EdgeS000G038082P01AtanP0 q11EdgeS000G038082P01AtanP1 q11EdgeS000G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c3030334197b36b : q11EdgeS000G038082P01AtanP2 = N3.frac (1798286923054497022242457981418869332788001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP2_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP2 = N3.frac (1798286923054497022242457981418869332788001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c3030334197b36b
  have hBridge2 : q11EdgeS000G038082P01AtanP1 = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_04cbbf5d190d0690
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1341002208445048394001 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1798286923054497022242457981418869332788001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP1 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (1798286923054497022242457981418869332788001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1798286923054497022242457981418869332788001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1798286923054497022242457981418869332788001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP1 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 1 q11EdgeS000G038082P01AtanP1 q11EdgeS000G038082P01AtanP2 q11EdgeS000G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7799db1c9521820 : q11EdgeS000G038082P01AtanP3 = N3.frac (2411506735233931318214965025579769448397388232740778256853182001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP3_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP3 = N3.frac (2411506735233931318214965025579769448397388232740778256853182001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7799db1c9521820
  have hBridge2 : q11EdgeS000G038082P01AtanP2 = N3.frac (1798286923054497022242457981418869332788001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c3030334197b36b
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1798286923054497022242457981418869332788001 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2411506735233931318214965025579769448397388232740778256853182001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP2 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (2411506735233931318214965025579769448397388232740778256853182001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2411506735233931318214965025579769448397388232740778256853182001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2411506735233931318214965025579769448397388232740778256853182001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP2 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 2 q11EdgeS000G038082P01AtanP2 q11EdgeS000G038082P01AtanP3 q11EdgeS000G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80940f8fe8f851ca : q11EdgeS000G038082P01AtanP4 = N3.frac (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP4_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP4 = N3.frac (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80940f8fe8f851ca
  have hBridge2 : q11EdgeS000G038082P01AtanP3 = N3.frac (2411506735233931318214965025579769448397388232740778256853182001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7799db1c9521820
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2411506735233931318214965025579769448397388232740778256853182001 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP3 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP3 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 3 q11EdgeS000G038082P01AtanP3 q11EdgeS000G038082P01AtanP4 q11EdgeS000G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c42dfd4babc0395 : q11EdgeS000G038082P01AtanP5 = N3.frac (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP5_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP5 = N3.frac (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c42dfd4babc0395
  have hBridge2 : q11EdgeS000G038082P01AtanP4 = N3.frac (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80940f8fe8f851ca
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3233835857628810493885074572158354373150499958463704810302687164922227129591609576001 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP4 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP4 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 4 q11EdgeS000G038082P01AtanP4 q11EdgeS000G038082P01AtanP5 q11EdgeS000G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e76713efb5bb5f2 : q11EdgeS000G038082P01AtanP6 = N3.frac (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanP6_exact : (q11EdgeS000G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P01AtanP6 = N3.frac (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e76713efb5bb5f2
  have hBridge2 : q11EdgeS000G038082P01AtanP5 = N3.frac (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c42dfd4babc0395
  have hBridge3 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36619697001 : Int) * (36619697001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1341002208445048394001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P01AtanDown ^ 2) = (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanDown) := pow_two q11EdgeS000G038082P01AtanDown
  have hBridge10 : (q11EdgeS000G038082P01AtanDown ^ 2) = N3.frac (1341002208445048394001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4336581026829021971614004093800536609444474162629401519660613669567716010503203585784182755011857601970001 : Int) * (1341002208445048394001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P01AtanP5 * (q11EdgeS000G038082P01AtanDown ^ 2)) = N3.frac (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P01AtanP5 * (q11EdgeS000G038082P01AtanDown ^ 2)) = q11EdgeS000G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P01AtanDown ^ 2) 5 q11EdgeS000G038082P01AtanP5 q11EdgeS000G038082P01AtanP6 q11EdgeS000G038082P01AtanP5_exact hBridge19
def q11EdgeS000G038082P01AtanSeries : QI := ⟨((571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Rat) / (5005 * 2 ^ 520)), ((571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082P01AtanShifted : QI := ⟨((571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Rat) / (5005 * 2 ^ 520)), ((571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082P01AtanPositive : QI := ⟨((503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G038082P01AtanValue : QI := ⟨((1690502660317 : Rat) / 1099511627776), ((1690502660319 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9114a2da86431c20 : q11EdgeS000G038082P01AtanSeries.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05abaae6ae96275b : q11EdgeS000G038082P01AtanSeries.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanSeries_exact : atser q11EdgeS000G038082P01AtanRatio = q11EdgeS000G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P01AtanRatio q11EdgeS000G038082P01AtanDown q11EdgeS000G038082P01AtanUp q11EdgeS000G038082P01AtanH0 q11EdgeS000G038082P01AtanP6 q11EdgeS000G038082P01AtanSeries
    q11EdgeS000G038082P01AtanDown_exact q11EdgeS000G038082P01AtanUp_exact q11EdgeS000G038082P01AtanH0_exact q11EdgeS000G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01AtanDown = N3.frac (36619697001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P01AtanUp = N3.frac (18309848501) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P01AtanH0 = N3.frac (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8c310fa4a9ce664
  have hBridge7 : q11EdgeS000G038082P01AtanP6 = N3.frac (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e76713efb5bb5f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36619697001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36619697001 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36619697001 : Int) * (993798854227405460193494155675561715648832768986508269474499945535704027267183783334268682630158852478591978527241942849517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (36392612921748555902658722812303394487535976119605762685137045501508484105739712216281752657839848922263896092776698171367871079198517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) = N3.frac (36392612921748555902658722812303394487535976119605762685137045501508484105739712216281752657839848922263896092776698171367871079198517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36619697001 : Int) * (5815364734078614123860356535591913836676841683950247518445592779194034515816966498002212089665219079729663350230660038830364001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) = N3.frac (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat)) = N3.frac (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((36392612921748555902658722812303394487535976119605762685137045501508484105739712216281752657839848922263896092776698171367871079198517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) - ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat))) = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((36392612921748555902658722812303394487535976119605762685137045501508484105739712216281752657839848922263896092776698171367871079198517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (212956894512259788129765340769205956884805343219904668884429766077919040955953055131809078551279366227984332877181314082206824155158061001 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (571947602256456627610388362026916880823958296302439373989880169083210430502558571026294611588785515923410539297046467304650524648360753855517086868203502718281 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) + ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat))) = N3.frac (571947602256456627610388362026916880823958296302439373989880169083210430502558571026294611588785515923410539297046467304650524648360753855517086868203502718281) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18309848501 : Int) * 1099511627776 - (36619697001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082P01AtanUp - q11EdgeS000G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((571947602256456627610388362026916880823958296302439373989880169083210430502558571026294611588785515923410539297046467304650524648360753855517086868203502718281 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) + ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P01AtanUp - q11EdgeS000G038082P01AtanDown)) = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P01AtanSeries.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9114a2da86431c20
  have hBridge52 : q11EdgeS000G038082P01AtanSeries.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05abaae6ae96275b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) - ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat))) = q11EdgeS000G038082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanH0) + ((q11EdgeS000G038082P01AtanDown * q11EdgeS000G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P01AtanUp - q11EdgeS000G038082P01AtanDown)) = q11EdgeS000G038082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86acb1ef48cc75e6 : q11EdgeS000G038082P01AtanShifted.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b45f3b60b2bfb560 : q11EdgeS000G038082P01AtanShifted.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanShifted_exact : atanS q11EdgeS000G038082P01AtanReduced = q11EdgeS000G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P01AtanReduced q11EdgeS000G038082P01AtanRatio q11EdgeS000G038082P01AtanIndex q11EdgeS000G038082P01AtanSeries q11EdgeS000G038082P01AtanShifted
    q11EdgeS000G038082P01AtanIndex_exact q11EdgeS000G038082P01AtanRatio_exact q11EdgeS000G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01AtanSeries.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9114a2da86431c20
  have hBridge5 : q11EdgeS000G038082P01AtanSeries.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05abaae6ae96275b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P01AtanSeries.lo) = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P01AtanSeries.hi) = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P01AtanShifted.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86acb1ef48cc75e6
  have hBridge17 : q11EdgeS000G038082P01AtanShifted.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b45f3b60b2bfb560
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P01AtanSeries.lo) = q11EdgeS000G038082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P01AtanSeries.hi) = q11EdgeS000G038082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ce7b62307460b831 : q11EdgeS000G038082P01AtanPositive.lo = N3.frac (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63afa7ee9f6295a0 : q11EdgeS000G038082P01AtanPositive.hi = N3.frac (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P01AtanPositive_exact : atanP q11EdgeS000G038082P01AtanMagnitude = q11EdgeS000G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P01AtanMagnitude q11EdgeS000G038082P01AtanReduced q11EdgeS000G038082P01AtanShifted q11EdgeS000G038082P01AtanPositive
    q11EdgeS000G038082P01AtanReduced_exact q11EdgeS000G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01AtanMagnitude = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10568964006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10568964006249999999 rfl
  have hInt7 : (1 : Int) * 10568964006250000000 < (317334652383555618167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306765688377305618166 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P01AtanShifted.lo = N3.frac (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86acb1ef48cc75e6
  have hBridge24 : q11EdgeS000G038082P01AtanShifted.hi = N3.frac (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b45f3b60b2bfb560
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (571947602272080979104719903144981774959073093662711107693918349693260511085483556579087538517487647969243316612701401094913164795952470973791924736161485049161 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P01AtanShifted.hi) = N3.frac (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (571947602256456627446411553252476843964038983910150787188580054803883835461547651146296950052701663471917548812561355309102588332931142012217832268731795747511 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P01AtanShifted.lo) = N3.frac (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P01AtanPositive.lo = N3.frac (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce7b62307460b831
  have hBridge46 : q11EdgeS000G038082P01AtanPositive.hi = N3.frac (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63afa7ee9f6295a0
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P01AtanShifted.hi) = q11EdgeS000G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P01AtanShifted.lo) = q11EdgeS000G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P01AtanValue_exact : atanI q11EdgeS000G038082P01AtanArgument = q11EdgeS000G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P01AtanArgument q11EdgeS000G038082P01AtanMagnitude q11EdgeS000G038082P01AtanPositive q11EdgeS000G038082P01AtanValue
    q11EdgeS000G038082P01AtanMagnitude_exact q11EdgeS000G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01AtanArgument = N3.frac (317334652383555618167) (10568964006250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10568964006250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10568964006249999999 rfl
  have hInt7 : (0 : Int) * 10568964006250000000 ≤ (317334652383555618167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317334652383555618167 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P01AtanPositive.lo = N3.frac (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce7b62307460b831
  have hBridge10 : q11EdgeS000G038082P01AtanPositive.hi = N3.frac (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63afa7ee9f6295a0
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1690502660317 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267806369284046574583161367682752745427950326823442137719102081305751299597146113925375515880979740943903182186461166552201001682067727481320450722276734968901416527748661248 rfl
  have hInt13 : (503788142526781742258052563966159914968492108620644544504784747785973691836239338327292183887685525603827893035593955682942679967107705387479708195658849231422295955934624923 : Int) * 1099511627776 < ((1690502660317 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59860030566357226605158920969689929708935541985468647708175384640671693422961809018439820360843265186900574894707596555821645698175400363317734889419802631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P01AtanPositive.lo) = N3.frac (1690502660317) 1099511627776 := root129_rdn_cert (1690502660317 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1690502660319 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267806374524254582667601921168627422126545406990070236498372775633755157352694440083452492520257911465090297306162956567621181453387501027853260489398214847319828135344603135 rfl
  have hInt17 : (503788142527079753117431457448652155589176639708540247880342115188668771345192130103297923052935334026860830949563310234352668304802011440598672988716789596400224737997013861 : Int) * 1099511627776 ≤ (1690502660319 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59860025326149218520718367483815253010340461818840548928904690312667835667413482860362843721565094665713459775005806540401465926855626816784925122298322752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G038082P01AtanPositive.hi) = N3.frac (1690502660319) 1099511627776 := root129_rup_cert (1690502660319 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P01AtanValue.lo = N3.frac (1690502660317) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G038082P01AtanValue.hi = N3.frac (1690502660319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690502660317 : Int) * 1099511627776 = (1690502660317 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P01AtanPositive.lo) = q11EdgeS000G038082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690502660319 : Int) * 1099511627776 = (1690502660319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P01AtanPositive.hi) = q11EdgeS000G038082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P01 : EV := ⟨⟨((-268413272291 : Rat) / 549755813888), ((-268413272289 : Rat) / 549755813888)⟩, ⟨((194663540821 : Rat) / 274877906944), ((778654163285 : Rat) / 1099511627776)⟩, ⟨((1690502660317 : Rat) / 1099511627776), ((1690502660319 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G038082P01AtU_exact : edge q11EdgeS000G038082P01U q11EdgeS000G038082Y = q11EdgeS000G038082P01 := by
  refine q11Edge082_exact q11EdgeS000G038082P01U q11EdgeS000G038082Y q11EdgeS000G038082P01LogArgument q11EdgeS000G038082P01AtanArgument q11EdgeS000G038082P01LogValue q11EdgeS000G038082P01AtanValue q11EdgeS000G038082P01
    q11EdgeS000G038082P01LogArgument_exact q11EdgeS000G038082P01AtanArgument_exact q11EdgeS000G038082P01LogValue_exact q11EdgeS000G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P01U = N3.frac (317334652383555618167) (156386324479140102500) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (156386324479140102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156386324479140102499 rfl
  have hInt18 : (0 : Int) * 156386324479140102500 ≤ (317334652383555618167 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317334652383555618167 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P01LogValue.lo = N3.frac (194663540821) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G038082P01LogValue.hi = N3.frac (778654163285) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194663540821 : Int) * (274877906944 : Int) = (194663540821 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) = N3.frac (194663540821) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778654163285 : Int) * (1099511627776 : Int) = (778654163285 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) = N3.frac (778654163285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P01AtanValue.lo = N3.frac (1690502660317) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G038082P01AtanValue.hi = N3.frac (1690502660319) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194663540821 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80214366123 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80214366123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42987145547491262364133621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317334652383555618167 : Int) * (-80214366123 : Int) * (42987145547491262364133621760000 : Int) = (-25454797989809464980181328156541 : Int) * 156386324479140102500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (-25454797989809464980181328156541) (42987145547491262364133621760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (1690502660317 : Int) * (2149357277374563118206681088 : Int) = (223335772117003040187265625 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.lo) = N3.frac (223335772117003040187265625) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42987145547491262364133621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42987145547491262364133621760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25454797989809464980181328156541 : Int) * 2149357277374563118206681088 + (223335772117003040187265625 : Int) * 42987145547491262364133621760000) * (42987145547491262364133621760000 : Int) = (-20988082547469404176436015656541 : Int) * 42987145547491262364133621760000 * 2149357277374563118206681088 := rfl
  have hBridge57 : ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.lo)) = N3.frac (-20988082547469404176436015656541) (42987145547491262364133621760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778654163285 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320857464491 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320857464491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317334652383555618167 : Int) * (-320857464491 : Int) * (171948582189965049456534487040000 : Int) = (-101819191958920525268341757007997 : Int) * 156386324479140102500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (-101819191958920525268341757007997) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (1690502660319 : Int) * (2149357277374563118206681088 : Int) = (223335772117267264287421875 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.hi) = N3.frac (223335772117267264287421875) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101819191958920525268341757007997 : Int) * 2149357277374563118206681088 + (223335772117267264287421875 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-83952330189539144125348007007997 : Int) * 171948582189965049456534487040000 * 2149357277374563118206681088 := rfl
  have hBridge77 : ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.hi)) = N3.frac (-83952330189539144125348007007997) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42987145547491262364133621760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-536826544582 : Int) * 42987145547491262364133621760000 ≤ (-20988082547469404176436015656541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38099578185020142714549052637184 rfl
  have hInt80 : (-20988082547469404176436015656541 : Int) * 1099511627776 < ((-536826544582 : Int)+1) * 42987145547491262364133621760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4887567362471119649584569122815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.lo))) = N3.frac (-536826544582) 1099511627776 := root129_rdn_cert (-536826544582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-536826544578 : Int)-1) * 171948582189965049456534487040000 < (-83952330189539144125348007007997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8707103998995561989220836835327 rfl
  have hInt84 : (-83952330189539144125348007007997 : Int) * 1099511627776 ≤ (-536826544578 : Int) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163241478190969487467313650204672 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.hi))) = N3.frac (-536826544578) 1099511627776 := root129_rup_cert (-536826544578 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P01.g.lo = N3.frac (-268413272291) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-536826544582 : Int) * 549755813888 = (-268413272291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.lo))) = q11EdgeS000G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P01.g.hi = N3.frac (-268413272289) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-536826544578 : Int) * 549755813888 = (-268413272289 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P01AtanValue.hi))) = q11EdgeS000G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P01.l.lo = N3.frac (194663540821) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194663540821 : Int) * 274877906944 = (194663540821 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.lo) = q11EdgeS000G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P01.l.hi = N3.frac (778654163285) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778654163285 : Int) * 1099511627776 = (778654163285 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P01LogValue.hi) = q11EdgeS000G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P01.a.lo = N3.frac (1690502660317) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690502660317 : Int) * 1099511627776 = (1690502660317 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G038082P01AtanValue.lo = q11EdgeS000G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P01.a.hi = N3.frac (1690502660319) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690502660319 : Int) * 1099511627776 = (1690502660319 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G038082P01AtanValue.hi = q11EdgeS000G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P01_exact : edge (q11EdgeS000G038082X - pinnedEdge 1) q11EdgeS000G038082Y = q11EdgeS000G038082P01 := by
  rw [q11EdgeS000G038082P01U_exact]
  exact q11EdgeS000G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
